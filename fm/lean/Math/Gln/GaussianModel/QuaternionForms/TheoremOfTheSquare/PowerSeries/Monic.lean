import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.PowerSeries.Parallelogram

noncomputable section
namespace QuaternionForms.Square
open GaussianFoundations.Laurent PowerSeries Set

variable {F B : Type} [VField F] [NRing B] {a : (𝒪 F)⟦X⟧} {m : ℝ}

structure Monic (a : (𝒪 F)⟦X⟧) (m : ℝ) : Prop where
  division : ∃ (n : ℕ) (p : Fin n → Const F) (b : Fin n → (Const F)⟦X⟧),
    Division a (fun i => 𝒪.ofConst F (p i)) (fun i => (𝒪.ofConst F).series (b i)) ∧ ∑ i, ‖p i‖ = m
  small {w : 𝒪 F} {s s' : ℝ} : Within s s' (w : F) → ∃ n, X ^ n ∈ img a ⊔ img (C w)

theorem division_smul {n} {p : Fin n → Const F} {b : Fin n → (Const F)⟦X⟧}
    (h : Division a (fun i => 𝒪.ofConst F (p i)) fun i => (𝒪.ofConst F).series (b i)) (g : 𝔖) :
    Division (g • a) (fun i => 𝒪.ofConst F (g • p i)) fun i => (𝒪.ofConst F).series (g • b i) :=
  ⟨by simpa [Pi.smul_def] using h.toIsBasisMod.smul (by simp) g, fun {f} e =>
    (smul_eq_zero_iff_eq g⁻¹).1 (h.regular (by simpa using congrArg (g⁻¹ • ·) e))⟩

theorem Monic.smul (h : Monic a m) (g : 𝔖) : Monic (g • a) m where
  division := let ⟨n, _, _, d, e⟩ := h.division; ⟨n, _, _, division_smul d g, by simpa⟩
  small {w _ _} l := (h.small (w := g⁻¹ • w) (l.smul _)).imp fun _ k => by simpa using (RIdeal.smul_mem_copy (g := g)).2 k

def Keeps (ρ : 𝒪 F →+* B) : Prop := ∀ ⦃a m n⦄ ⦃e : Fin n → 𝒪 F⦄ ⦃ι⦄, Monic a m → Division a e ι → Division (map ρ a) (fun j => ρ (e j)) fun j => map ρ (ι j)

theorem Keeps.id : Keeps (.id (𝒪 F)) := fun _ _ _ _ _ _ h => h

theorem Keeps.series {ρ : 𝒪 F →+* B⟦X⟧} {ψ : 𝒪 F →+* B} (h : Keeps ψ) (e : ∀ b, constantCoeff (ρ b) = ψ b) : Keeps ρ :=
  fun _ _ _ _ _ k d => d.map_series ρ ψ e (h k d)

theorem exists_small {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {s s' : ℝ} (p : 0 ≤ s) (l : s < s') (y : γ) : ∃ w : 𝒪 F, w ⫫ y ∧ Within s s' (w : F) := by
  obtain ⟨w, h⟩ := exists_within F l
  obtain ⟨g, k⟩ := exists_apart_copy (𝒪.mk w (le_trans (by simpa) h.le)) y
  exact ⟨_, k, h.smul g⟩

theorem keeps_act (T : SeriesSpace F) (i) : Keeps (constantCoeff.comp (act T i).toRingHom) := fun a _ _ c b k d => by
  obtain ⟨M, p, h⟩ := T.exists_cofinal
  obtain ⟨w, o, l⟩ := exists_small (F := F) p.le (lt_add_one M) (T.frame, (T.perm i)⁻¹ • (a, c, b))
  obtain ⟨o, o'⟩ := apart_prod.1 o
  rw [← smul_apart_smul (g := T.perm i), smul_inv_smul, apart_prod, apart_prod] at o'
  have pass : Passes a c b (T.perm i • w) :=
    ⟨(Series.C_apart₁ o'.1).comm, fun j => ⟨(o'.2.1.symm.apply j).symm.comm, (Series.C_apart₁ (o'.2.2.symm.apply j).symm).comm⟩⟩
  have := (h w 1 o).1 (by simpa using l.le); rw [pow_one, X_dvd_iff] at this
  obtain ⟨n, m⟩ := k.small (w := T.perm i • w) (l.smul _)
  obtain ⟨x, y, e⟩ := mem_img_sup_img.1 m
  have z : constantCoeff (act T i (T.perm i • w)) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply] at this ⊢
    simp only [act, Act.smul_apply_smul, Series.coeff_copy₁, T.actOver_apply, NHom.coeff_series₁, this, map_zero, smul_zero]
  have pow (n) : d.matrix X ^ (n + 1) = d.matrix (X ^ (n + 1)) := by
    induction n with
    | zero => simp
    | succ n q => rw [pow_succ', q, pow_succ' X (n + 1), d.matrix_mul (commute_X a).symm.mem_stab]
  have nil : (d.matrix X).map (constantCoeff.comp (act T i).toRingHom) ^ (n + 1) = 0 := by
    rw [← Matrix.map_pow, pow, pow_succ, e]
    refine Matrix.ext fun _ _ => ?_
    simp [-map_smul, d.matrix_apply, add_mul, mul_assoc, d.rem_eq_zero.2 (mul_mem_img a _), pass.rem d, z]
  refine d.map _ ?_
  generalize (d.matrix X).map (constantCoeff.comp (act T i).toRingHom) = A at nil
  have it (x n) : A.mulVec^[n] x = (A ^ n).mulVec x := by
    induction n with
    | zero => simp
    | succ n q => rw [Function.iterate_succ_apply', q, pow_succ', Matrix.mulVec_mulVec]
  exact contracts_of_nilpotent (T := .mk' A.mulVec A.mulVec_add) (n := n + 1) fun x => (it _ _).trans (by rw [nil, Matrix.zero_mulVec])

theorem Keeps.map {ρ : 𝒪 F →+* B⟦X⟧} (h : Keeps (constantCoeff.comp ρ)) : Keeps ((map C).comp ρ) :=
  (h.series (ρ := C.comp (constantCoeff.comp ρ)) (by simp)).series fun _ => by
    simp only [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map]

theorem Keeps.const {ρ : 𝒪 F →+* B⟦X⟧} (h : Keeps (constantCoeff.comp ρ)) : Keeps (C.comp ρ) := (h.series (ρ := ρ) (by simp)).series (by simp)

theorem Monic.div {σ : Type} [Finite σ] (h : Monic a m) {φ : 𝒪 F →ᵣ B} {ρ : 𝒪 F →+* B} (k : Keeps ρ) {t : σ → B} {f : Frame} (af : a ⫫ f)
    (const : ∀ c : Const F, c ⫫ f → ρ (𝒪.ofConst F c) = φ (𝒪.ofConst F c)) (ap : ∀ i, t i ⫫ a) (comm : ∀ i, Commute (C (t i)) (map ρ a)) :
    Div φ (.closure (range t)) (map ρ a) m := by
  obtain ⟨n, p, b, d, r, pf, pt, bf, bt⟩ : ∃ (n : ℕ) (p : Fin n → Const F) (b : Fin n → (Const F)⟦X⟧),
      Division a (fun i => 𝒪.ofConst F (p i)) (fun i => (𝒪.ofConst F).series (b i)) ∧ ∑ i, ‖p i‖ = m ∧ p ⫫ f ∧ p ⫫ t ∧ b ⫫ f ∧ b ⫫ t := by
    obtain ⟨n, p, b, d, r⟩ := h.division
    obtain ⟨g, e, o⟩ := (apart_prod.2 ⟨af, (pi_apart.2 ap).symm⟩).exists_copy (p, b)
    exact ⟨n, g • p, g • b, e ▸ division_smul d g, by simpa, by simp at o; tauto⟩
  refine ⟨Fin n, inferInstance, fun j => 𝒪.ofConst F (p j), fun j => (φ.comp (𝒪.ofConst F)).series (b j), ?_, r, fun s o => ?_⟩
  · convert k h d using 2 with j j
    exacts [(const _ (pf.apply j)).symm, PowerSeries.ext fun n => by simp [const _ (Series.coeff_apart₁ (bf.apply j))]]
  induction o using Submonoid.closure_induction with
  | one => simpa using fun _ => one_apart.symm
  | mul x y _ _ p q =>
    rw [map_mul]; exact ⟨p.1.mul_left q.1, fun j => ⟨(mul_apart (p.2 j).1.symm (q.2 j).1.symm).symm, (p.2 j).2.mul_left (q.2 j).2⟩⟩
  | mem _ o =>
    obtain ⟨i, rfl⟩ := o
    refine ⟨comm i, fun j => ?_⟩
    have := (pt.apply j).symm.apply i; have := (bt.apply j).symm.apply i
    exact ⟨by apart, Apart.comm (by apart)⟩

variable {D R : Type} [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} {Δ : Disc S} {P Q : Profile D}
  {f : Pair F} [CommMonoid R] [Stage R]

theorem exists_monic (h : Δ.IsEqn P Q f) (k : f ⫫ Δ.frames) (i) : ∃ m ∈ Icc P.mass Q.mass, Monic (pair Δ.toSeriesSpace i f) m := by
  obtain ⟨n, p, b, d⟩ := Δ.exists_division h.spans k
  have rk (P : Profile D) : SRk ⊤ (Δ.K P) = .ofReal P.mass := by
    simpa [show P - 0 = P by ext; simp] using Δ.rk_ker (P := 0) (Q := P) (x := .id F) (by simp [Point.depth])
  have e : SRk ⊤ (img (Δ.pair f)) = .ofReal (∑ i, ‖p i‖) := by
    simpa [ENNReal.ofReal_sum_of_nonneg] using! Free.along_eq (φ := up (.id (𝒪 F))) (w := 0) d.toIsBasisMod Rk (by simp) (by simp) (by simp)
  have l := (PreDisc.spans_iff k).1 h.spans
  have : Monic (Δ.pair f) _ := ⟨⟨n, p, b, d, rfl⟩, fun w => (Δ.exists_X_pow_mem Q _).imp fun _ m => sup_le_sup l (deep_le_img w) m⟩
  refine ⟨∑ i, ‖p i‖, ⟨?_, ?_⟩, ?_⟩
  · rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← rk, ← e]; exact Gauge.anti_right _ (img_le.2 ((PreDisc.vanishes_iff k).1 h.vanishes))
  · rw [← ENNReal.ofReal_le_ofReal_iff (by simp), ← rk, ← e]; exact Gauge.anti_right _ l
  obtain ⟨g, p, q⟩ := (Δ.lies_pair.of_frame (k.symm.apply 0).symm).symm.exists_glue (g := Δ.perm i) (h := 1)
    (by rw [one_smul]; exact pair_apart (k.symm.apply i))
  simpa [← Act.smul_apply_smul, p, q, pair] using this.smul g

namespace Space
variable (Δ) (M : Space F R)

def Eqn (e : Edge) (r : R) (P Q : Profile D) : Prop := ∃ f, f ⫫ Δ.frames ∧ M.ψ r = ev Δ.toSeriesSpace e f ∧ Δ.IsEqn P Q f

def Num (j : Option (Fin 3)) (r : R) (κ : ℝ) : Prop := ∃ w : 𝒪 F, w ⫫ Δ.frames ∧ M.ψ r = val Δ.toSeriesSpace j w ∧ Within 1 κ (w : F)

end Space

set_option maxHeartbeats 800000 in
variable (Δ) in
theorem exists_space {ι : Type} [Finite ι] {P Q : ι → Profile D} (h : ∀ i, P i ⋐ Q i) {κ : ℝ} (l : 1 < κ) :
    ∃ (R : Type) (_ : CommMonoid R) (_ : Stage R) (M : Space F R) (f : Edge → ι → R) (w : Option (Fin 3) → R), M.w = w none ∧ (∀ j, M.Num Δ j (w j) κ) ∧
      ∀ e i, M.Eqn Δ e (f e i) (P i) (Q i) ∧ ∃ m ∈ Icc (P i).mass (Q i).mass, M.IsEquationOfMass e.fst (f e i) m := by
  obtain ⟨f, w, hf, hw, af, aw, ff, fw, ww⟩ : ∃ (f : Edge → ι → Pair F) (w : Option (Fin 3) → 𝒪 F), (∀ e i, Δ.IsEqn (P i) (Q i) (f e i)) ∧
      (∀ j, Within 1 κ (w j : F)) ∧ (∀ e i, f e i ⫫ Δ.frames) ∧ (∀ j, w j ⫫ Δ.frames) ∧ (∀ e i e' i', (e, i) ≠ (e', i') → f e i ⫫ f e' i') ∧
      (∀ e i j, f e i ⫫ w j) ∧ ∀ j k, j ≠ k → w j ⫫ w k := by
    choose f _ hf using fun i => Δ.exists_eqn (h i) ()
    obtain ⟨w, -, hw⟩ := exists_small (F := F) zero_le_one l ()
    obtain ⟨a, o⟩ := exists_frame Δ.frames
    obtain ⟨c, inj⟩ := Countable.exists_injective_nat (Edge × ι ⊕ Option (Fin 3))
    exact ⟨fun e i => fresh a (c (.inl (e, i))) (f i), fun j => fresh a (c (.inr j)) w, fun _ _ => PreDisc.isEqn_smul.2 (hf _),
      fun _ => hw.smul _, fun _ _ => o.of_frame (fresh_apart ..), fun _ => o.of_frame (fresh_apart ..),
      fun _ _ _ _ n => fresh_apart_fresh _ (inj.ne (Sum.inl_injective.ne n)) .., fun _ _ _ => fresh_apart_fresh _ (inj.ne (by simp)) ..,
      fun _ _ n => fresh_apart_fresh _ (inj.ne (by simpa)) ..⟩
  let T := Δ.toSeriesSpace
  have cw (e i j) : Commute (ev T e (f e i)) (val T j (w j)) := by
    obtain ⟨e', k, o⟩ : ∃ e k, ev T e (ConfigurationRing.var F k (w j)) = val T j (w j) := match j with
      | none => ⟨.x, 1, ev_snd (aw _)⟩ | some 0 => ⟨.x, 0, ev_fst (aw _)⟩ | some 1 => ⟨.z, 0, ev_fst (aw _)⟩ | some 2 => ⟨.u, 0, ev_fst (aw _)⟩
    exact o ▸ commute_ev (NHom.apart _ (fw ..).symm).symm (af ..) (NHom.apart _ (aw j)) ..
  obtain ⟨R, _, ψ, r, er⟩ := exists_monoid (f := Sum.elim (fun p : Edge × ι => ev T p.1 (f p.1 p.2)) fun j => val T j (w j)) <| by
    rintro (p | j) (q | k) n
    exacts [commute_ev (ff _ _ _ _ (by simpa using n)) (af ..) (af ..) .., cw .., (cw ..).symm, commute_val (ww _ _ (by simpa using n)) (aw _) (aw _) ..]
  obtain ⟨_, ⟨model⟩⟩ := exists_model ψ (Len.along (up (up (up (.id (𝒪 F))))).toRingHom)
  let t₁ : Option ι → (𝒪 F)⟦X⟧ := fun o => o.elim (C (w none)) fun i => pair T 0 (f .x i)
  let t₂ : Option ι ⊕ ι → (𝒪 F)⟦X⟧⟦X⟧ := Sum.elim (fun o => C (t₁ o)) fun i => (up (.id (𝒪 F))).series (pair T 1 (f .z i))
  have comm (o e i) : Commute (C (t₂ o)) (ev T e (f e i)) := by
    have this (n) := (Commute.all (r n) (r (.inl (e, i)))).map ψ; simp only [er] at this
    obtain (_ | k) | k := o; exacts [this (.inr none), this (.inl (.x, k)), this (.inl (.z, k))]
  have pp {e e' i i' j k} (n : j ≠ k) (o : e ≠ e') : pair T j (f e i) ⫫ pair T k (f e' i') :=
    Act.apply_apart (pair_apart (Act.apply_apart (pair_apart (T.frames_apart n.symm)) ((af ..).symm.apply _).symm).symm)
      (Act.apply_apart (pair_apart ((af ..).symm.apply _)) (ff _ _ _ _ (by simp [o.symm]))).symm
  have pw {e i j} : pair T j (f e i) ⫫ w none := Act.apply_apart (pair_apart ((aw _).symm.apply _)) (fw ..)
  have a₁ {e i k} (n : 0 ≠ k) (ne : .x ≠ e) (o) : t₁ o ⫫ pair T k (f e i) := match o with | none => Series.C_apart₁ pw.symm | some _ => pp n ne
  have a₂ {e i} (n : .x ≠ e) (n' : .z ≠ e) (o) : t₂ o ⫫ pair T 2 (f e i) := match o with
    | .inl o => Series.C_apart₁ (a₁ (by simp) n o) | .inr _ => NHom.apart _ (pp (by simp) n')
  have pf {e i j} (k) (n : j ≠ k) : pair T j (f e i) ⫫ T.frames k := Act.apply_apart (pair_apart (T.frames_apart n)) ((af ..).symm.apply _).symm
  refine ⟨R, _, _, ⟨ψ, model, r (.inr none), w none, er _, (hw _).unit, (hw _).hasMean.1, .closure (range t₁), .closure (range t₂),
    Submonoid.subset_closure ⟨none, rfl⟩, Submonoid.closure_le (S := (Submonoid.closure (range t₂)).comap C).2
      (range_subset_iff.2 fun o => Submonoid.subset_closure (s := range t₂) ⟨.inl o, rfl⟩)⟩,
    fun e i => r (.inl (e, i)), fun j => r (.inr j), rfl, fun j => ⟨_, aw j, er _, hw j⟩, fun e i => ⟨⟨_, af e i, er _, hf e i⟩, ?_⟩⟩
  obtain ⟨m, mem, mo⟩ := exists_monic (hf e i) (af e i) e.fst
  refine ⟨m, mem, (er _).symm ▸ ev_apart (fw ..) (af ..) (aw _).symm, ?_⟩
  cases e
  · exact ⟨_, Submonoid.subset_closure ⟨some i, rfl⟩, er _, by
      simpa [Submonoid.powers_eq_closure] using! mo.div (φ := .id _) .id (t := fun _ : Unit => w none) (pf 1 (by decide)) (fun _ _ => rfl)
        (fun _ => pw.symm) fun _ => (Series.C_apart₁ pw.symm).comm⟩
  · exact ⟨_, Submonoid.subset_closure ⟨.inr i, rfl⟩, er _, mo.div (ρ := C) (Keeps.id.series (by simp)) (pf 0 (by decide)) (fun _ _ => rfl)
      (a₁ (by decide) (by simp)) fun o => (comm (.inl o) .z i).of_map (f := C) C_injective⟩
  all_goals change Div _ _ (ψ _) _; rw [er]
  · exact mo.div (keeps_act T 1).map (pf 1 (by decide)) (fun _ h => by simp [act_const h]) (a₂ (by simp) (by simp)) fun o => comm o .u i
  · exact mo.div (keeps_act T 0).const (pf 0 (by decide)) (fun _ h => by simp [act_const h]) (a₂ (by simp) (by simp)) fun o => comm o .v i

end QuaternionForms.Square
