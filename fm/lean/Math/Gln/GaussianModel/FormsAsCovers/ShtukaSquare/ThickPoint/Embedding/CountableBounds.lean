import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Square
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Countable

noncomputable section

namespace FormsAsCovers.Blur.Thick.Embed
open Grand Grand.Count GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Real Set FormsAsCovers.Blur.Dense FormsAsCovers.Blur.Dense.SquareField

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Finite ι] {Λ : ℝ}

local notation "𝕊" => Sht (matrices L) n

variable {y x : SitedFieldEmbedding (Sht (matrices L) n) Ω}

variable (y x) in
def Free (A : Lin.Sub 𝕊 ι) : Prop := ∀ C, exc (snd L n C) (fst L n A) ≤ exc (x C) (y A)

variable (y x) in
def Meets (A : Lin.Sub 𝕊 Unit) (Λ : ℝ) : Prop := ∀ C, exc (snd L n C) (fst L n A) ≤ Λ * exc (x C) (y A) + Λ⁻¹ * rawHull (legFunctions _ n) Λ ⊤ A

theorem meets_of_le {A : Lin.Sub 𝕊 Unit} (p : 0 < Λ) (h : ∀ C, ⨅ D, exc ⊤ D + Λ * exc (snd L n D) (fst L n A) ≤ exc ⊤ C + Λ * exc (x C) (y A)) (same : SameFibre y x) : Meets y x A Λ := fun C => by
  have z : 0 < 1 + Λ⁻¹ := by positivity
  suffices (exc (snd L n C) (fst L n A) - Λ * exc (x C) (y A) + rawHull (legFunctions _ n) Λ ⊤ A) / (1 + Λ⁻¹) ≤ rawHull (legFunctions _ n) Λ ⊤ A by rw [div_le_iff₀ z] at this; linarith
  refine le_rawHull fun K m => (div_le_iff₀ z).2 ?_
  have a : rawHull (legFunctions _ n) Λ ⊤ A ≤ _ := le_trans (le_ciInf fun D => Action.rawHull_le _ (legFunctions _ n).top p.le (SquareField.isSquare.le D A)) (h (C ⊔ K))
  have b : exc (x (C ⊔ K)) (y A) ≤ exc (x C) (y A) + exc K A := by
    rw [x.map_sup, ← y.excess_hom_eq K, same m]; linarith [Super.excess_submodular₃ (x C) (x K) (y A), exc_nonneg (x C ⊓ x K) (y A)]
  have t : exc (snd L n C) (fst L n A) ≤ exc C K + exc K A := (excess_triangle₄ _ (snd L n K) _).trans (add_le_add (by simp) (by simp [← SquareField.isSquare.same m]))
  have e : exc ⊤ K = exc ⊤ (C ⊔ K) + exc C K := by simp [exc]
  linarith [mul_nonneg (inv_pos.2 p).le (exc_nonneg ⊤ K), inv_mul_cancel_left₀ p.ne' (exc K A), mul_le_mul_of_nonneg_left b p.le]

theorem Meets.of_sys {A B : Lin.Sub 𝕊 Unit} (h : Meets y x A Λ) (e : sys ⊤ A = sys ⊤ B) : Meets y x B Λ := fun C => by
  obtain ⟨g, -, a⟩ := Sys.exists_perm ⊤ A; obtain ⟨g', -, b⟩ := Sys.exists_perm ⊤ B
  obtain ⟨g, rfl⟩ : ∃ g, perm g A = B := ⟨g'⁻¹ * g, by rw [perm_mul, ← a, e, b]; simp⟩
  obtain ⟨C, rfl⟩ : ∃ D, perm g D = C := ⟨perm g⁻¹ C, by simp⟩
  have : rawHull (legFunctions _ n) Λ ⊤ (perm g A) = rawHull (legFunctions _ n) Λ ⊤ A := by simpa using unnormalisedHull_perm (k := legFunctions _ n) (Λ := Λ) (N := ⊤) (A := A) g
  simpa [this] using h C

theorem free_of_grows {A : Lin.Sub 𝕊 Unit} {e : ℝ} (ne : A ≠ ⊤) (grows : (Sht.scaling _ n).Grows e (sys ⊤ A))
    (h : ∀ (p : ℕ) (u : ℚ) B, sys ⊤ B = sys ⊤ A ^ p → Meets y x B (exp (p * ((u : ℝ) ^ 2 / 2)))) : Free y x A := fun C => by
  by_contra! lt
  have top {Ω' : Lin} [Tensor Ω'] (X) (y : SitedFieldEmbedding 𝕊 Ω') : exc X (y A) ≤ exc ⊤ A := (excess_mono₃ le_top le_rfl).trans (by simp [exc])
  have ρ : 0 < exc ⊤ A := by linarith [top (snd L n C) (fst L n), exc_nonneg (x C) (y A)]
  have share {Ω' : Lin} [Tensor Ω'] (X) (y : SitedFieldEmbedding 𝕊 Ω') : ∃ s ∈ Icc 0 1, exc X (y A) = exc ⊤ A * s :=
    ⟨_, ⟨div_nonneg (exc_nonneg ..) ρ.le, (div_le_one ρ).2 (top X y)⟩, (mul_div_cancel₀ _ ρ.ne').symm⟩
  obtain ⟨s, m, k₁⟩ := share (snd L n C) (fst L n); obtain ⟨r, m', k₂⟩ := share (x C) y
  obtain ⟨u, u0, gap⟩ := exists_rat_btwn (show 0 < (s - r) / 4 by rw [k₁, k₂] at lt; linarith [lt_of_mul_lt_mul_left lt ρ.le])
  replace h (p) := h p u
  generalize (u : ℝ) = u at *
  have u1 : |u| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [m'.1, m.2]⟩
  obtain ⟨c, grows⟩ := grows
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨p, p1, big, slow⟩ := ((cast.eventually_ge_atTop 1).and (((tendsto_exp_atTop.comp (cast.atTop_mul_const (by positivity : 0 < u ^ 2 / 2))).eventually_ge_atTop 4).and
    (cast.eventually (((isLittleO_log_id_atTop.const_mul_left e).add (Asymptotics.isLittleO_const_id_atTop (c + 2))).def (by positivity : 0 < u ^ 2 / 4))))).exists
  obtain ⟨B, Z, -, -, -, -, -, pow, val⟩ := exists_codes C A p
  have Λ0 := exp_pos (p * (u ^ 2 / 2))
  have sq : (exp (p * (u ^ 2 / 2)))⁻¹ ^ 2 = exp (-(p * u ^ 2)) := by rw [← exp_neg, ← exp_nat_mul]; ring_nf
  have few : (sys ⊤ B).hull (Sht.consts _ n) (exp (p * (u ^ 2 / 2))) / exp (p * (u ^ 2 / 2)) ≤ 1 / 2 := by
    have a := hull_div_mul_log_le (k := Sht.consts _ n) ((over_top.2 ne).pow p) Λ0
    have b : ent (Sht.consts _ n) (sys ⊤ A ^ p) ≤ e * log p + c := by
      simpa [Scaling.emb_one] using grows (Finset.range p) 1 p p1 (by simp) fun _ _ => ⟨inv_le_one_of_one_le₀ p1, p1⟩
    rw [log_exp] at a; rw [id, Real.norm_natCast] at slow
    exact le_of_mul_le_mul_right (by rw [pow]; linarith [le_of_abs_le slow]) (by positivity : 0 < p * (u ^ 2 / 2))
  have hi := h p B pow (Z (p * (s - 2 * u)))
  have rare : successes r p (p * (s - 2 * u)) ≤ exp (-(p * u ^ 2)) := (chernoff m' u1 (fun t => by rw [successes]; split_ifs; exacts [one_le_exp (by nlinarith), exp_nonneg _]) (fun _ _ => rfl) ..).trans
    (exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left gap.le (mul_nonneg p.cast_nonneg u0.le)]))
  have lo : 1 - successes s p (p * (s - 2 * u)) ≤ exp (-(p * u ^ 2)) := (chernoff (u := -u) (f := (1 - successes s · ·)) m (by simpa)
    (fun t => by rw [successes]; split_ifs; exacts [by simpa using exp_nonneg _, by simpa using by nlinarith]) (fun _ _ => by rw [successes]; ring) ..).trans_eq (by ring_nf)
  rw [Sys.hull_sys, ← Sys.rank_sys, pow, Sys.rank_pow, Sys.rank_sys, div_right_comm, div_le_iff₀ (by positivity), div_eq_inv_mul] at few
  rw [val _ _ k₁, val _ _ k₂] at hi
  grw [unnormalisedHull_anti_const Λ0.le consts_le, few, rare] at hi
  replace big := inv_anti₀ four_pos big
  rw [← sq] at hi lo
  rw [mul_left_comm, pow_two _⁻¹, mul_inv_cancel_left₀ Λ0.ne'] at hi
  have := pow_le_pow_left₀ (inv_pos.2 Λ0).le big 2
  dsimp only [Function.comp_apply] at big
  linarith [mul_pos (pow_pos ρ p) (show 0 < successes s p (p * (s - 2 * u)) - (exp (p * (u ^ 2 / 2)))⁻¹ - 1 / 2 by linarith)]

theorem Free.copies (same : SameFibre y x) {A : ι → Lin.Sub 𝕊 Unit} (h : Free y x (.pi A)) (p : ι → Equiv.Perm Site) : Free y x (.pi fun a => perm (p a) (A a)) := fun C => by
  choose θ m u _ e using fun a => Volume.Exact.exchanges (k := Sht.consts (matrices L) n) {⟨A a⟩} (subset_univ _) (countable_singleton _) (p a) ∅ countable_empty nofun
  replace e (a) := (Laurent.Op.turn_eq_iff (u a)).1 (e a _ rfl)
  obtain ⟨R, k, rel⟩ : ∃ R : Lin.Sub 𝕊 ((ι × Unit) ⊕ (ι × Unit)), legFunctions _ n R ∧ ∀ v w, R.Rel v w ↔ (fun a => θ a.1 (v a)) = w :=
    ⟨.inter fun a : ι × Unit => (θ a.1).graph.comap (.prod (.pull fun _ => a) (.pull fun _ => a)),
      Class.inter (legFunctions _ n).toClass fun a => Class.comap _ (consts_le (m _)), fun v w => by simp [funext_iff]⟩
  have bij : Function.Bijective fun (v : ι × Unit → Lin.M 𝕊) a => θ a.1 (v a) := .piMap fun a => by
    obtain ⟨t, e⟩ := u a.1; exact e ▸ Function.bijective_iff_has_inverse.2 ⟨t⁻¹.1, fun v => congr($t.inv_mul v), fun v => congr($t.mul_inv v)⟩
  have mem (X v) : (fun a => θ a.1 (v a)) ∈ R.relImage X ↔ v ∈ X := by simp [rel, bij.1.eq_iff]
  have mem' (X v) : v ∈ R.relSymm.relImage X ↔ (fun a => θ a.1 (v a)) ∈ X := by simp [rel]
  have ext {X Y : Lin.Sub 𝕊 (ι × Unit)} (h : ∀ v, v ∈ X ↔ (fun a => θ a.1 (v a)) ∈ Y) : R.relImage X = Y := SetLike.ext (bij.2.forall.2 fun v => (mem ..).trans (h v))
  have key {Ω : Lin} [Tensor Ω] {y x : SitedFieldEmbedding 𝕊 Ω} (s : SameFibre y x) (X Y) : exc (x (R.relImage X)) (y (R.relImage Y)) = exc (x X) (y Y) := by
    have le (R : Lin.Sub 𝕊 ((ι × Unit) ⊕ (ι × Unit))) (e : y R = x R) (X Y) : exc (x (R.relImage X)) (y (R.relImage Y)) ≤ exc (x X) (y Y) := by
      simpa [e] using exc_relImage_le₂ (R := x R) (R' := x R) (X := x X) (X' := y Y)
    have back (X) : R.relSymm.relImage (R.relImage X) = X := SetLike.ext fun v => (mem' ..).trans (mem ..)
    exact (le R (s k) ..).antisymm (by simpa only [back] using le R.relSymm (by simp [s k]) (R.relImage X) (R.relImage Y))
  rw [← ext (mem' C), ← ext (X := .pi A) (Y := .pi fun a => perm (p a) (A a)) (by simp only [Lin.Sub.mem_pi]; exact fun v => forall_congr' fun a => (e a _).symm), key same, key SquareField.isSquare.same]
  exact h _

variable {X : Type*} {l : Filter X} [CountableInterFilter l] {E : X → Lin} [∀ z, Tensor (E z)] {y x : ∀ z, SitedFieldEmbedding (Sht (matrices L) n) (E z)}
  (h : ∀ A, ∀ Λ > 0, ∀ᶠ z in l, Meets (y z) (x z) A Λ)
include h

theorem eventually_free_unit (A : Lin.Sub 𝕊 Unit) : ∀ᶠ z in l, Free (y z) (x z) A := by
  obtain ⟨B, tame, lim⟩ := mem_closure_iff_seq_limit.1 (Sht.dense_tame A)
  have this (i p) : ∃ C : Lin.Sub 𝕊 Unit, sys ⊤ C = sys ⊤ (B i) ^ p := let ⟨C, _, _, k⟩ := exists_codes ⊤ (B i) p; ⟨C, k.2.2.2.2.1⟩
  choose C e using this
  filter_upwards [eventually_countable_forall.2 fun q : ℕ × ℕ × ℚ => h (C q.1 q.2.1) _ (exp_pos (q.2.1 * ((q.2.2 : ℝ) ^ 2 / 2)))] with z k D
  have t {Ω : Lin} [Tensor Ω] (y : SitedFieldEmbedding 𝕊 Ω) (Z) : Tendsto (fun i => exc Z (y (B i))) atTop (𝓝 (exc Z (y A))) :=
    (((show Continuous (exc Z) by fun_prop).comp y.isometry.continuous).tendsto A).comp lim
  refine le_of_tendsto_of_tendsto' (t ..) (t ..) fun i => ?_
  obtain top | ne := eq_or_ne (B i) ⊤
  · simp [top, exc]
  exact free_of_grows ne (Sht.IsTame.grows ⟨B i, ne, tame i, rfl⟩) (fun p u _ eq => (k (i, p, u)).of_sys ((e i p).trans eq.symm)) D

variable (same : ∀ z, SameFibre (y z) (x z))
include same

theorem eventually_free (A : Lin.Sub 𝕊 ι) : ∀ᶠ z in l, Free (y z) (x z) A := by
  cases isEmpty_or_nonempty ι
  · exact .of_forall fun _ _ => (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp [exc_nonneg]))
  obtain ⟨S, c, oA⟩ := Site.exists_large (eventually_on A)
  obtain ⟨Φ, packs, m, o⟩ := Class.Ample.exists_packing (P := (Sht.consts (matrices L) n).toClass) ⟨⟨SubField.closed _, SubField.perm_mem _⟩, Sht.packings _ n⟩ ι c
  obtain ⟨T, c', oΦ⟩ := Site.exists_large (eventually_on Φ)
  replace oΦ := On.inter oΦ o
  filter_upwards [eventually_free_unit h (pack Φ A)] with z k C
  obtain ⟨T', c'', oC⟩ := Site.exists_large (eventually_on C)
  obtain ⟨g, fix, off⟩ := Site.exists_move_off c c'' (c'.mono (inter_subset_left (t := Sᶜ))) (disjoint_compl_right.mono_right inter_subset_right)
  have key {Ω : Lin} [Tensor Ω] {y x : SitedFieldEmbedding 𝕊 Ω} (s : SameFibre y x) : exc (x (pack Φ (perm g C))) (y (pack Φ A)) = exc (x C) (y A) / Nat.card ι := by
    rw [Hom.map_pack, Hom.map_pack, s (consts_le m)]
    refine ((packs.hom x.toHom).excess_pack_eq_div_card ⟨_, x.on (On.image oC g), x.on (On.compl oΦ off.symm)⟩ ⟨S, y.on oA, x.on o⟩).trans (congrArg (· / _) ?_)
    conv_lhs => rw [← On.fixed oA fix]
    simp
  have := k (pack Φ (perm g C))
  rwa [key (same z), key SquareField.isSquare.same, div_le_div_iff_of_pos_right (Nat.cast_pos.2 Nat.card_pos)] at this

theorem eventually_embeds [∀ z, Complete (E z)] : ∀ᶠ z in l, ∃ φ : SitedFieldEmbedding (SquareField L n) (E z), φ.comp (fst L n) = y z ∧ φ.comp (snd L n) = x z := by
  obtain ⟨s, c, gen⟩ := Powers.hasGenerators_shtuka (L := L) n
  have := c.to_subtype
  filter_upwards [eventually_countable_forall.2 fun k => eventually_countable_forall.2 fun g : Fin k → s => eventually_free h same (.pi fun a => (g a).1)] with z free
  have type : SameType ((snd L n).transfer (x z)) (fun g : s => fst L n g.1) fun g => y z g.1 := .of_pi fun k p g _ m => by
    obtain ⟨C, rfl⟩ := (snd L n).range_apply.1 m
    simpa [excess_eq_rank_sub_rank_inf₂, inf_comm] using (SquareField.isSquare.excess_le_excess_generic (same z) C _).antisymm ((free k g).copies (same z) p C)
  have all {ι : Type} [Finite ι] (Y : (SquareField L n).Sub ι) : (snd L n).range.adjoin (fun g : s => fst L n g.1) Y := SquareField.mem ((SitedFieldEmbedding.range_le _).2 fun _ _ Y =>
    (gen (((fst L n).toPartialFieldEmb ⊤).preimage ((snd L n).range.adjoin fun g : s => fst L n g.1))
      (fun _ _ Y m => ⟨trivial, SubField.le_adjoin (snd L n).range _ ⟨Y, trivial, (SquareField.isSquare.same (consts_le m)).symm⟩⟩)
      (fun A m => ⟨trivial, SubField.adjoin_self _ (fun g : s => fst L n g.1) ⟨A, m⟩⟩) (X := Y) trivial).2) (SubField.le_adjoin _ _) Y
  let φ := type.extend.after (.id (SquareField L n)) fun _ _ => all
  have right {ι : Type} [Finite ι] (Y : Lin.Sub 𝕊 ι) : φ (snd L n Y) = x z Y := (type.extend_const ((snd L n).range_self Y)).trans (by simp)
  exact ⟨φ, SitedFieldEmbedding.ext fun _ _ Y => gen (.equalizer (φ.comp (fst L n)) (y z))
    (fun _ _ Y m => (congrArg (φ ·) (SquareField.isSquare.same (consts_le m))).trans ((right Y).trans (same z (consts_le m)).symm)) (fun A m => type.extend_gen ⟨A, m⟩) trivial, SitedFieldEmbedding.ext fun _ _ => right⟩

end FormsAsCovers.Blur.Thick.Embed
