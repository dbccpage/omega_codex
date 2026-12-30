import Gln.GaussianModel.Foundations.Moduli.Tripod.Coordinates
import Gln.GaussianModel.Foundations.Moduli.Tripod.Truncation

noncomputable section
namespace GaussianFoundations.Moduli.Tripod
open Lin.Sub Set Filter Topology Galois
open Lines (Flags Ind Space)
variable {Ω : Lin} [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {T e : ℝ}

theorem Like.rk_step {V : Rough Ω ι} {W : Rough Ω κ} (h : Like V W T e) (v : V.Valid) (w : W.Valid) {p : ℝ × ℝ × ℝ} (l : p.1 ≤ T) :
    |exc (V.step p) V.zero / V.unit - exc (W.step p) W.zero / W.unit| ≤ e * 2 := by
  let U : Rough Ω Unit := ⟨⊥, 1, ⊤, ⊤, ⊤⟩; have u : U.Valid := ⟨one_pos, monotone_const, antitone_const, antitone_const, by simp [U], by simp [U]⟩
  have k {ι : Type} [Finite ι] {V : Rough Ω ι} (v : V.Valid) : ranks U V (.box p p) = exc (V.step p) V.zero / V.unit := by
    rw [ranks_eq (g := 1) u v ⟨∅, by simp [Rough.In, U], by simp [Rough.In]⟩]
    simp [Rough.rank, Rough.eval, Rough.null, excess_sup_self₃, U, Rough.step]
  have := h u (.box p p) (by simpa); rw [k v, k w] at this; simpa [size, U] using this

theorem tendsto_of_near {l : Filter ℕ} {f g e : ℕ → ℝ} {r} (h : Tendsto g l (𝓝 r)) (z : Tendsto e l (𝓝 0)) (k : ∀ᶠ n in l, |f n - g n| ≤ e n) :
    Tendsto f l (𝓝 r) := by simpa using (squeeze_zero_norm' (f := fun n => f n - g n) k z).add h

section
variable {K : ℕ → Lin} [∀ n, Tensor (K n)] (Λ : Ultra (hyperfilter ℕ) K Ω)

include Λ in
theorem rich_limit_of_termwise [Λ.Termwise] (r : ∀ n, (⊤ : SubField (K n)).Rich) : (⊤ : SubField Ω).Rich := by
  have lim {ι : Type} [Finite ι] {Θ : ∀ n, (K n).Sub (ι ⊕ Unit)} (p : ∀ n, IsPacking (Θ n)) : IsPacking (Λ.lim Θ) :=
    ⟨⟨Λ.lim fun n => packBase (Θ n), by simpa using Λ.lim_congr (.of_forall (p · |>.packs.map_fst))⟩,
      by simpa using Λ.lim_congr (.of_forall (p · |>.target)), by simpa using Λ.lim_congr (.of_forall (p · |>.functional)),
      by simpa using Λ.lim_congr (.of_forall (p · |>.injective))⟩
  refine ⟨fun ι _ _ => ⟨_, lim fun n => ((r n).packings ι).choose_spec.1, trivial⟩, fun g R c f ι _ X _ ε pos => ?_⟩
  obtain ⟨X, rfl⟩ := Ultra.surjective Λ X
  choose Θ _ o p d using fun n => (r n).swaps g R c f (X := X n) trivial _ (half_pos pos)
  refine ⟨Λ.lim Θ, trivial, Λ.on_lim trivial (.of_forall o), lim p, lt_of_le_of_lt ?_ (half_lt_self pos)⟩
  simpa [turn, pack, packAlong] using le_of_tendsto' (Ultra.tendsto_dist Λ _ _) (d · |>.le)

structure IsLim (V : ∀ n, Rough (K n) ι) (W : Rough Ω ι) : Prop where
  terms (n : ℕ) : (V n).Valid
  valid : W.Valid
  zero : W.zero = Λ.lim fun n => (V n).zero
  step (p : ℝ × ℝ × ℝ) : W.step p = Λ.lim fun n => (V n).step p
  unit : Tendsto (fun n => (V n).unit) (hyperfilter ℕ) (𝓝 W.unit)

variable {Λ} in
theorem IsLim.size {V : ∀ n, Rough (K n) ι} {W} (h : IsLim Λ V W) (t) : Tendsto (fun n => size (V n) t) (hyperfilter ℕ) (𝓝 (size W t)) := by
  have := h.step (t, 0, 0); simp only [h.valid.step_A, (h.terms _).step_A] at this
  rw [Tripod.size, this, h.zero]; exact (Ultra.tendsto_excess₂ ..).div h.unit h.valid.unit_pos.ne'

variable {Λ} in
theorem IsLim.ranks [Λ.Termwise] {V : ∀ n, Rough (K n) ι} {V' : ∀ n, Rough (K n) κ} {W W'} (h : IsLim Λ V W) (h' : IsLim Λ V' W') (τ) :
    Tendsto (fun n => ranks (V n) (V' n) τ) (hyperfilter ℕ) (𝓝 (ranks W W' τ)) := by
  obtain ⟨S, c, a, b⟩ := Site.exists_large ((h.valid.eventually_on.and h'.valid.eventually_on).and
    (eventually_countable_forall.2 fun n => (h.terms n).eventually_on.and (h'.terms n).eventually_on))
  obtain ⟨g, d⟩ := Site.exists_disjoint c c
  simp only [ranks_eq h.valid h'.valid ⟨S, a.1, a.2.map fun _ o => On.compl (On.image o g) d⟩,
    fun n => ranks_eq (h.terms n) (h'.terms n) ⟨S, (b n).1, (b n).2.map fun _ o => On.compl (On.image o g) d⟩]
  refine .div ?_ (h.unit.mul h'.unit) (mul_pos h.valid.unit_pos h'.valid.unit_pos).ne'
  have z : W.null (W'.map (perm g ·)) = Λ.lim fun n => (V n).null ((V' n).map (perm g ·)) := by simp [Rough.null, Rough.map, h.zero, h'.zero]
  have s {Ω : Lin} [Tensor Ω] (V : Rough Ω κ) (p) : (V.map (perm g ·)).step p = perm g (V.step p) := by simp [Rough.step, Rough.map]
  convert Ultra.tendsto_excess₂ Λ _ _
  simp only [Rough.eval, z, s, h.step, h'.step]; induction τ <;> simp [*]

theorem exists_ind (Y : ∀ n, (K n).Sub (Fin (n + 1))) :
    ∃ X : Ind Ω ℕ, ∀ {ι : Type} [Finite ι] (f : ι → ℕ), X.part f = Λ.lim fun n => (Y n).comap (sel _ f) :=
  Ind.exists_parts _ fun f g => by
    rw [← Λ.lim_comap _ trivial]; refine congrArg _ (funext fun n => Lin.Sub.ext fun x => ?_)
    simp only [Lin.Sub.mem_comap, selectionMatrix_apply, Lines.place_push]

def limInd (Y : ∀ n, (K n).Sub (Fin (n + 1))) : Ind Ω ℕ := (exists_ind Λ Y).choose

theorem part_limInd (Y) (f : ι → ℕ) : (limInd Λ Y).part f = Λ.lim fun n => (Y n).comap (sel _ f) := (exists_ind Λ Y).choose_spec f

theorem limInd_mono {Y Z} (l : ∀ n, Y n ≤ Z n) : limInd Λ Y ≤ limInd Λ Z := Ind.le_iff.2 fun _ => by
  simp only [Ind.on, part_limInd]; exact Ultra.lim_mono _ (.of_forall fun n => Lin.Sub.comap_mono _ (l n))

variable [Complete Ω]

theorem exists_tripod {W : ∀ n, Rough (K n) (Fin (n + 1))} (w : ∀ n, (W n).Valid) (u : Tendsto (fun n => (W n).unit) (hyperfilter ℕ) (𝓝 1)) :
    let V (F : Finset ℕ) n := carry (W n) (.comap (sel _ ((↑) : F → ℕ))) 1
    (∀ t a c, ∀ᶠ F in atTop, Tendsto (fun n => exc ((V F n).step (t, a, c)) (V F n).zero / (V F n).unit) (hyperfilter ℕ)
      (𝓝 (max (t - max a 0 - max c 0) 0))) →
    ∃ b t l d x m, let A : Flags Ω := ⟨⟨ℕ, b, t, l⟩, d, x, m⟩; A.IsTripod ∧ A.unit = 1 ∧ ∀ F : Finset ℕ, IsLim Λ (V F) (truncate A F) := by
  intro V h; let D t := limInd Λ fun n => (W n).A t; have z (t) : limInd Λ _ ≤ D t := limInd_mono Λ fun n => (w n).le_A t
  let E : Space Ω := ⟨ℕ, _, ⨆ t, D t, le_iSup_of_le 0 (z 0)⟩
  let A : Flags Ω := ⟨E, fun t => ⟨D t, z t, le_iSup D t⟩, fun a => ⟨E.top ⊓ limInd Λ _, le_inf E.le (limInd_mono Λ fun n => (w n).zero_x a), inf_le_left⟩,
    fun a => ⟨E.top ⊓ limInd Λ _, le_inf E.le (limInd_mono Λ fun n => (w n).zero_m a), inf_le_left⟩⟩
  have zero (F : Finset ℕ) : E.bot.on F = Λ.lim fun n => (V F n).zero := part_limInd ..
  have step (F : Finset ℕ) (t a c) : (A.deg t ⊓ A.x a ⊓ A.m c).1.on F = Λ.lim fun n => (V F n).step (t, a, c) := by
    change (D t ⊓ ((⨆ t, D t) ⊓ limInd Λ _) ⊓ ((⨆ t, D t) ⊓ limInd Λ _)).on F = _
    rw [inf_assoc, ← inf_inf_distrib_left, ← inf_assoc, inf_eq_left.2 (le_iSup D t)]; simp [D, V, Rough.step, part_limInd, inf_assoc]
  have rk (t a c) : ∀ᶠ F : Finset ℕ in atTop, exc ((A.deg t ⊓ A.x a ⊓ A.m c).1.on F) (E.bot.on F) = max (t - max a 0 - max c 0) 0 :=
    (h t a c).mono fun F h => (congrArg₂ exc (step F ..) (zero F)).trans <| (div_one _).symm.trans <|
      tendsto_nhds_unique ((Ultra.tendsto_excess₂ ..).div (by simpa [V]) one_ne_zero) h
  have rank (t a c) : (A.deg t ⊓ A.x a ⊓ A.m c).rank = .ofReal (max (t - max a 0 - max c 0) 0) :=
    le_antisymm (Ind.excess_le ((rk t a c).mono fun _ e => (congrArg _ e).le)) (let ⟨_, e⟩ := (rk t a c).exists; e ▸ Ind.ofReal_excess_part_le_excess ..)
  have x : Lines.IsFlag A.x := ⟨fun _ _ l => inf_le_inf_left E.top (limInd_mono Λ fun n => (w n).anti_x l),
    fun l => Subtype.ext (inf_eq_left.2 (iSup_le fun _ => limInd_mono Λ fun n => (w n).le_x l))⟩
  have m : Lines.IsFlag A.m := ⟨fun _ _ l => inf_le_inf_left E.top (limInd_mono Λ fun n => (w n).anti_m l),
    fun l => Subtype.ext (inf_eq_left.2 (iSup_le fun _ => limInd_mono Λ fun n => (w n).le_m l))⟩
  have deg (t) : A.deg t ⊓ A.x 0 ⊓ A.m 0 = A.deg t := by rw [x.top le_rfl, m.top le_rfl, inf_top_eq, inf_top_eq]
  have unit : A.unit = 1 := by rw [Flags.unit, ← deg, rank]; simp
  have a : A.IsTripod := by
    refine ⟨fun _ _ l => limInd_mono Λ fun n => (w n).mono l, top_unique (iSup_le (f := D) fun t => le_iSup A.deg t), fun t => ?_, x, m,
      by simp [unit], fun t a c p q => by rw [rank, unit]; simp [p, q]⟩
    obtain ⟨F, e⟩ := (rk t 0 0).exists; have r := rank t 0 0; rw [← e, deg] at r
    have l := Ind.of_part_le (Subtype.val : F → ℕ) (D t)
    have : (A.space.induce (.of Subtype.val ((A.deg t).1.on F))).rank = (A.deg t).rank :=
      (congrArg (Ind.excess · E.bot) ((Space.Sub.val_induce (E := E) (l.trans (le_iSup D t))).trans (sup_comm ..))).trans <|
        (Ind.isExcess.sup_left ..).trans ((Ind.excess_of ..).trans r.symm)
    exact ⟨F, (Space.Sub.isExcess.eq_of_rank_le (Space.Sub.induce_le_iff.2 (inf_le_left.trans l)) this.ge ((this.trans r).trans_ne (by simp))).symm⟩
  exact ⟨_, _, E.le, A.deg, A.x, A.m, a, unit, fun F => ⟨fun n => valid_carry (w n) (fun _ _ => Lin.Sub.comap_mono _) one_pos, valid_truncate a F, zero F,
    fun p => (step_truncate (A := A) F p).trans (step F ..), show Tendsto _ _ (𝓝 A.unit) by simpa [unit, V]⟩⟩

end

theorem exists_limit {Φ : Lin} [Tensor Φ] (k : (⊤ : SubField Φ).HasPackings) {ι : ℕ → Type} [∀ n, Finite (ι n)] {V : ∀ n, Rough Φ (ι n)}
    (v : ∀ n : ℕ, (V n).Near ((n + 2 : ℝ) ^ 2)⁻¹) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (j : SitedFieldEmbedding Φ Ω) (A : Flags Ω), A.IsTripod ∧
      MadeOver Φ A ∧ ∀ τ, ∀ᶠ F in atTop,
        Tendsto (fun n => ranks (V n) (V n) τ) (hyperfilter ℕ) (𝓝 (ranks (truncate A F) (truncate A F) τ)) ∧
        ∀ {κ : Type} [Finite κ] {U : Rough Φ κ}, U.Valid → Tendsto (fun n => ranks U (V n) τ) (hyperfilter ℕ) (𝓝 (ranks (U.map (j ·)) (truncate A F) τ)) := by
  have pos (n : ℕ) : 0 < ((n + 2 : ℝ) ^ 2)⁻¹ := by positivity
  have big (n : ℕ) : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℝ) ^ 2)⁻¹⁻¹ := by rw [inv_inv]; norm_cast; nlinarith
  choose K _ i W w u im rich st using fun n => exists_standard k (v n) (pos n) (by rw [one_div]; gcongr; nlinarith [n.cast_nonneg (α := ℝ)]) (by simp) (big n)
  obtain ⟨Ω, _, Λ, _⟩ := Ultra.exists_tensor (hyperfilter ℕ) K; have := Ultra.complete Λ
  have inv : Tendsto (fun n : ℕ => (n + 2 : ℝ)⁻¹) (hyperfilter ℕ) (𝓝 0) :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop.mono_left Nat.hyperfilter_le_atTop
  have small : Tendsto (fun n : ℕ => ((n + 2 : ℝ) ^ 2)⁻¹) (hyperfilter ℕ) (𝓝 0) := by simpa using inv.pow 2
  have like (t : ℝ) : ∀ᶠ F : Finset ℕ in atTop, ∀ᶠ n : ℕ in hyperfilter ℕ, t ≤ ((n + 2 : ℝ) ^ 2)⁻¹⁻¹ ∧
      Like (carry (W n) (.comap (sel _ ((↑) : F → ℕ))) 1) ((V n).map (i n ·)) t ((n + 2 : ℝ)⁻¹ * 10) := (eventually_ge_atTop (.range ⌈t⌉₊)).mono fun F s => by
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop ⌈t⌉₊)] with n l
    exact ⟨(Nat.ceil_le.1 (Nat.le_succ_of_le l)).trans (big n), (st n _ (Nat.le_succ_of_le l) F s).mono (Nat.le_ceil t) (by push_cast; field_simp; linarith)⟩
  have err {f : ℕ → ℝ} {r} (h : Tendsto f (hyperfilter ℕ) (𝓝 r)) : Tendsto (fun n : ℕ => (n + 2 : ℝ)⁻¹ * 10 * f n) (hyperfilter ℕ) (𝓝 0) := by
    simpa using (inv.mul_const 10).mul h
  have v' (n) := (v n).map (i n).toEmb
  obtain ⟨_, _, _, _, _, _, a, unit, lim⟩ := exists_tripod Λ w
    (by simpa using (tendsto_of_near tendsto_const_nhds (by simpa using small.const_mul 2) (.of_forall u)).inv₀ one_ne_zero)
    fun t a c => (like t).mono fun F h => tendsto_of_near (tendsto_of_near tendsto_const_nhds small (h.mono fun n h => (v' n).rk_step (pos n) h.1 a c))
      (err tendsto_const_nhds) (h.mono fun n h => h.2.rk_step (valid_carry (w n) (fun _ _ => Lin.Sub.comap_mono _) one_pos) (v' n).1 le_rfl)
  let j : SitedFieldEmbedding Φ Ω := ⟨Λ.limEmb (fun n => (i n).toEmb) fun _ => trivial, by simp⟩
  refine ⟨Ω, _, this, j, _, a, ⟨fun I κ _ _ X _ ε p => ?_, unit, fun s => rich_limit_of_termwise Λ (rich · s)⟩, fun τ => (like (max τ.deg τ.swap.deg)).mono fun F h => ?_⟩
  · choose Y e using fun i => Ultra.surjective Λ (X i)
    obtain ⟨n, h⟩ := (eventually_all.2 fun i : I × I => Metric.tendsto_nhds.1 (Ultra.tendsto_rk Λ fun n => Y i.1 n ⊓ Y i.2 n) _ (half_pos p)).exists
    obtain ⟨μ, _, Z, u, r, q, z, k⟩ := im n (Y · n) (fun _ => trivial) _ (half_pos p)
    exact ⟨μ, _, Z, u, r, q, z, fun i j => (abs_sub_le ..).trans ((add_le_add (k i j) (by simpa [e, Real.dist_eq] using (h (i, j)).le)).trans (add_halves ε).le)⟩
  have key {κ : Type} [Finite κ] {U : ∀ n, Rough (K n) κ} {U'} (l : IsLim Λ U U') := tendsto_of_near (l.ranks (lim F) τ) (err ((l.size _).const_mul _))
    (h.mono fun n h => h.2.symm (l.terms n) τ (le_max_left ..))
  have sz := tendsto_of_near tendsto_const_nhds small (h.mono fun n h => (v' n).rk_step (pos n) (le_of_max_le_right h.1) 0 0)
  simp only [(v' _).step_A] at sz
  refine ⟨tendsto_of_near (key (lim F)) (err (sz.const_mul τ.swap.size)) (h.mono fun n h => ?_), fun {κ _ U} u => ?_⟩
  · rw [← ranks_map (v n).1 (v n).1 (i n), ← ranks_swap (v' n).1 (v' n).1, ← ranks_swap ((lim F).terms n) (v' n).1]
    exact h.2.symm (v' n).1 τ.swap (le_max_right ..)
  exact (key (U := fun n => U.map (i n ·)) (U' := U.map (j ·)) ⟨fun n => u.map fun _ _ => (i n).mono, u.map fun _ _ => j.mono, rfl,
    by simp [Rough.step, Rough.map, j], tendsto_const_nhds⟩).congr fun n => by rw [ranks_map u (v n).1]

theorem hasLimits [ByRanks] [Truncations] : HasLimits := ⟨fun {Φ _ _ I ι _} l _ V k h => by
  have pos (n : ℕ) : 0 < ((n + 2 : ℝ) ^ 2)⁻¹ := by positivity
  choose s m c using fun n => eventually_prod_self_iff'.1 (h _ (pos n))
  have ex (n) : ∃ i, ∀ k ≤ n, i ∈ s k := ((finite_le_nat n).eventually_all.2 fun n _ => m n).exists
  choose i hi using ex
  obtain ⟨Ω, _, _, j, A, a, im, H⟩ := exists_limit k fun n => (c n _ (hi n n le_rfl) _ (hi n n le_rfl)).left
  have key (ε) (p : 0 < ε) : ∀ᶠ F in atTop, (truncate A F).Close ε (truncate A F) ∧ ∀ᶠ i in l, ((V i).map (j ·)).Close ε (truncate A F) := by
    obtain ⟨δ, d, t, C⟩ := close_of_ranks p; obtain ⟨N, b⟩ := exists_nat_ge δ⁻¹
    replace c (x u y v) := (c N x u y v).mono (pos N) (inv_le_of_inv_le₀ d (b.trans (by norm_cast; nlinarith)))
    filter_upwards [eventually_near a d, t.eventually_all.2 fun τ _ => H τ] with F n H
    have ex {f : Term → ℕ → ℝ} {r : Term → ℝ} (h : ∀ τ ∈ t, Tendsto (f τ) (hyperfilter ℕ) (𝓝 (r τ))) : ∃ n, N ≤ n ∧ ∀ τ ∈ t, |f τ n - r τ| ≤ δ :=
      (((eventually_ge_atTop N).filter_mono Nat.hyperfilter_le_atTop).and (t.eventually_all.2 fun τ m => h τ m (Metric.closedBall_mem_nhds _ d))).exists
    refine ⟨?_, mem_of_superset (m N) fun x u => ?_⟩
    · obtain ⟨M, l, r⟩ := ex fun τ m => (H τ m).1; exact C (c _ (hi M N l) _ (hi M N l)) n n r
    · have v := (c x u x u).left; obtain ⟨M, l, r⟩ := ex fun τ m => (H τ m).2 v.1; exact C (c x u _ (hi M N l)) (v.map _) n r
  exact ⟨Ω, _, _, j, A, ⟨a, Truncations.hasGraph a a fun ε p => tendsto_diag.frequently ((key ε p).mono fun _ => And.left).frequently⟩, im,
    fun ε p => (key ε p).mono fun _ => And.right⟩⟩

end GaussianFoundations.Moduli.Tripod
