import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.LineBundleDivision

namespace Maass.Varieties.Printed.Sheaves
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {W W' Y Y' Z K : ∀ n, (Ω n).Sub Unit} {u u' : I → ℝ} {w c Λ : ℝ} {ξ η : 𝓕.Cl} {S : I → Set Site}

variable (𝓕) in
def corank (u : I → ℝ) (W Y : ∀ n, (Ω n).Sub Unit) : ℝ := 𝓕.lim fun n => exc (W n) (Y n) / u n

variable (𝓕) in
structure IsSubspace (u : I → ℝ) (W Y : ∀ n, (Ω n).Sub Unit) : Prop where
  pos (n) : 0 < u n
  const (n) : 𝓕.const n (W n)
  field (n) : 𝓕.field n (Y n)
  tendsto : Tendsto (fun n => exc (W n) (Y n) / u n) 𝓕.𝒰 (𝓝 (corank 𝓕 u W Y))

variable (𝓕) in
structure HasClass (u : I → ℝ) (W Y : ∀ n, (Ω n).Sub Unit) (ξ : 𝓕.Cl) : Prop extends IsSubspace 𝓕 u W Y where
  rational : 0 < corank 𝓕 u W Y → 𝓕.Rational (system W Y)
  eq : corank 𝓕 u W Y • 𝓕.cls (system W Y) = ξ

def Lies (S : I → Set Site) (W Y : ∀ n, (Ω n).Sub Unit) : Prop := ∀ n, On (S n) (W n) ∧ On (S n) (Y n)

theorem system_mul (o : Lies S W Y) (o' : Lies Sᶜ W' Z) : system (W ⊓ W') (Y ⊔ Z) = system W Y * system W' Z :=
  funext fun n => (sys_mul (o n).1 (o n).2 (o' n).1 (o' n).2).symm

theorem isSubspace (p : ∀ n, 0 < u n) (k : ∀ n, 𝓕.const n (W n)) (f : ∀ n, 𝓕.field n (Y n))
    (t : Tendsto (fun n => exc (W n) (Y n) / u n) 𝓕.𝒰 (𝓝 w)) : IsSubspace 𝓕 u W Y ∧ corank 𝓕 u W Y = w :=
  have e : corank 𝓕 u W Y = w := 𝓕.lim_eq t
  ⟨⟨p, k, f, e ▸ t⟩, e⟩

namespace IsSubspace
variable (h : IsSubspace 𝓕 u W Y)
include h

theorem nonneg : 0 ≤ corank 𝓕 u W Y := ge_of_tendsto' h.tendsto fun n => div_nonneg (exc_nonneg ..) (h.pos n).le

theorem «over» (p : 0 < corank 𝓕 u W Y) : 𝓕.Over (system W Y) :=
  (h.tendsto.eventually_const_lt p).mono fun n l => Sys.over_sys.2 ⟨h.const n, h.field n, (div_pos_iff_of_pos_right (h.pos n)).1 l⟩

theorem of_le (k : ∀ n, 𝓕.const n (W' n)) (f : ∀ n, 𝓕.field n (Y' n)) (l : ∀ n, exc (W' n) (Y' n) ≤ exc (W n) (Y n)) : IsSubspace 𝓕 u W' Y' :=
  ⟨h.pos, k, f, 𝓕.tendsto_lim <| (h.tendsto.eventually_le_const (lt_add_one _)).mono fun n b =>
    ⟨div_nonneg (exc_nonneg ..) (h.pos n).le, (div_le_div_of_nonneg_right (l n) (h.pos n).le).trans b⟩⟩

theorem inf (h' : IsSubspace 𝓕 u W Z) : IsSubspace 𝓕 u W (Y ⊓ Z) := by
  refine ⟨h.pos, h.const, fun n => (𝓕.field n).inf (h.field n) (h'.field n), 𝓕.tendsto_lim <|
    ((h.tendsto.add h'.tendsto).eventually_le_const (lt_add_one _)).mono fun n b => ⟨div_nonneg (exc_nonneg ..) (h.pos n).le, le_trans ?_ b⟩⟩
  have := h.pos n
  grw [← add_div, Pi.inf_apply, Hulls.excess_inf_eq_add₂, inf_le_left]

theorem mul (h' : IsSubspace 𝓕 u' W' Z) (o : Lies S W Y) (o' : Lies Sᶜ W' Z) :
    IsSubspace 𝓕 (u * u') (W ⊓ W') (Y ⊔ Z) ∧ corank 𝓕 (u * u') (W ⊓ W') (Y ⊔ Z) = corank 𝓕 u W Y * corank 𝓕 u' W' Z :=
  isSubspace (fun n => mul_pos (h.pos n) (h'.pos n)) (fun n => (𝓕.const n).inf (h.const n) (h'.const n)) (fun n => Class.sup _ (h.field n) (h'.field n)) <|
    (h.tendsto.mul h'.tendsto).congr fun n => by simp [excess_inf_sup_of_on_compl₂ (o n).1 (o n).2 (o' n).1 (o' n).2, mul_div_mul_comm]

theorem tendsto_tiltHt (i) (l : 0 ≤ Λ) : Tendsto (fun n => tiltHt (Λ * 𝓕.unit n) (((𝓕.term n).height i).emb (W n ⊓ Y n)) / 𝓕.unit n / u n) 𝓕.𝒰
    (𝓝 (corank 𝓕 u W Y * 𝓕.tilt (system W Y) i Λ)) := by
  have e (n) := ((𝓕.term n).height i).emb.map_inf ((𝓕.term n).le (h.const n)) (h.field n)
  simp only [e]
  obtain z | p := h.nonneg.eq_or_lt'
  · rw [z, zero_mul]
    refine squeeze_zero (fun n => ?_) (fun n => ?_) (by simpa [z] using h.tendsto.const_mul Λ) <;> have := h.pos n <;> have := 𝓕.unit_pos n
    · exact div_nonneg (div_nonneg (tiltHt_nonneg (by positivity) _) this.le) (h.pos n).le
    · grw [Height.tiltHt_le_mul_excess _ (h.const n) (h.field n) (by positivity)]; exact le_of_eq (by field_simp)
  refine (h.tendsto.mul ((h.over p).tendsto_tilt i l)).congr fun n => ?_
  rw [← Height.excess_mul_tilt_eq_tiltHt _ (h.const n) (h.field n) (mul_unit_nonneg_for_price 𝓕 l n), system]; ring

theorem hasClass (b : ∀ i, ∃ c, ∀ Λ : ℕ, corank 𝓕 u W Y * 𝓕.tilt (system W Y) i Λ ≤ c) : ∃ ξ, HasClass 𝓕 u W Y ξ := by
  choose c b using b
  exact ⟨_, h, fun p => ((h.over p).rational fun i Λ => (le_div_iff₀' p).2 (b i Λ)).1, rfl⟩

theorem hasClass_zero (k : ∀ n, 𝓕.const n (Y n)) : HasClass 𝓕 u W Y 0 := by
  have key (p) := (h.over p).rational (a := 0) fun i Λ => (h.over p).tilt_le Λ.cast_nonneg <| .of_forall fun n =>
    (Height.tilt_const _ (h.const n) (k n) (mul_unit_nonneg_for_price 𝓕 Λ.cast_nonneg n)).trans_le (by simp)
  refine ⟨h, fun p => (key p).1, ?_⟩
  obtain z | p := h.nonneg.eq_or_lt'
  exacts [by simp [z], by simp [cls_eq_zero fun i => ((key p).2 i).antisymm (deg_nonneg _ i)]]

end IsSubspace

namespace HasClass
variable (h : HasClass 𝓕 u W Y ξ)
include h

theorem unique (h' : HasClass 𝓕 u W Y η) : ξ = η := h.eq.symm.trans h'.eq

theorem tilt_le (i) (Λ : ℕ) : corank 𝓕 u W Y * 𝓕.tilt (system W Y) i Λ ≤ corank 𝓕 u W Y * 𝓕.deg (system W Y) i := by
  obtain z | p := h.nonneg.eq_or_lt'
  exacts [by simp [z], mul_le_mul_of_nonneg_left ((h.rational p).tilt_le i Λ) p.le]

theorem generating (k : ∀ n, 𝓕.const n (W' n)) (f : ∀ n, 𝓕.field n (Y' n)) (l : W' ≤ W) (e : W' ⊓ Y' = W' ⊓ Y) (g : W ≤ W' ⊔ Y) :
    ∃ η ≤ ξ, HasClass 𝓕 u W' Y' η := by
  replace e (n) : W' n ⊓ Y' n = W' n ⊓ Y n := congrFun e n
  have i : 𝓕.Incl (system W' Y') (system W Y) := incl_of_zero <| .of_forall fun n => Sys.incl_sys (l n) (by simp [e])
    (by rw [← Hulls.exc_sup_eq_sub_of_le (l n), sup_comm, zero_mul]; exact (excess_eq_zero₂.2 (g n)).le)
  have ⟨s, c⟩ := isSubspace h.pos k f <| h.tendsto.congr fun n => by
    rw [excess_eq_rank_sub_rank_inf₂ (W' n), e, ← excess_eq_rank_sub_rank_inf₂, exc, exc, le_antisymm (sup_le (g n) le_sup_right) (sup_le_sup_right (l n) (Y n))]; rfl
  refine ⟨_, ?_, s, fun p => i.rational (s.over p) (h.rational (c ▸ p)), rfl⟩
  rw [← h.eq, ← c]
  obtain z | p := s.nonneg.eq_or_lt'
  exacts [by simp [z], smul_le_smul_of_nonneg_left (i.cls_le (s.over p) (h.rational (c ▸ p))) p.le]

theorem congr (f : ∀ n, 𝓕.field n (Y' n)) (e : W ⊓ Y' = W ⊓ Y) : HasClass 𝓕 u W Y' ξ := by
  obtain ⟨η, l, a⟩ := h.generating h.const f le_rfl e le_sup_left
  obtain ⟨_, m, b⟩ := a.generating h.const h.field le_rfl e.symm le_sup_left
  exact l.antisymm (b.unique h ▸ m) ▸ a

theorem pieces (k : ∀ n, 𝓕.const n (K n)) (l : K ≤ W) : ∃ α β, HasClass 𝓕 u K Y α ∧ HasClass 𝓕 u W (Y ⊔ K) β ∧ α + β ≤ ξ := by
  have a := h.of_le k h.field fun n => excess_mono₃ (l n) le_rfl
  have b := h.of_le (Y' := Y ⊔ K) h.const (fun n => Class.sup _ (h.field n) ((𝓕.term n).le (k n))) fun n => excess_mono₃ le_rfl le_sup_left
  have e := tendsto_nhds_unique b.tendsto ((h.tendsto.sub a.tendsto).congr fun n => by rw [Pi.sup_apply, Hulls.exc_sup_eq_sub_of_le (l n), sub_div])
  obtain z | p := h.nonneg.eq_or_lt'
  · have x : corank 𝓕 u K Y = 0 := by linarith [a.nonneg, b.nonneg]
    exact ⟨_, _, ⟨a, by simp [x], rfl⟩, ⟨b, by simp [e, x, z], rfl⟩, by simp [← h.eq, e, x, z]⟩
  have t : Tendsto (fun n => exc (K n) (Y n) / exc (W n) (Y n)) _ _ :=
    (a.tendsto.div h.tendsto p.ne').congr fun n => div_div_div_cancel_right₀ (h.pos n).ne' ..
  have c : ∀ᶠ n in 𝓕.𝒰, _ := .of_forall fun n => And.intro (k n) (l n)
  have r := Rational.pieces (h.rational p) c t
  refine ⟨_, _, ⟨a, fun q => r.1 (div_pos q p), rfl⟩, ⟨b, fun q => r.2.1 ((div_lt_one p).2 (by linarith)), rfl⟩, ?_⟩
  have := smul_le_smul_of_nonneg_left (cls_pieces (h.rational p) c t) p.le
  rw [smul_add, smul_smul, smul_smul, mul_one_sub, mul_div_cancel₀ _ p.ne', ← e] at this
  exact this.trans h.eq.le

theorem directSum (h' : HasClass 𝓕 u W' Z η) (l : Y ≤ W) (l' : Z ≤ W') (d : ∀ n, Disjoint (W n) (W' n)) : HasClass 𝓕 u (W ⊔ W') (Y ⊔ Z) (ξ + η) := by
  have ⟨s, e⟩ := isSubspace (W := W ⊔ W') (Y := Y ⊔ Z) h.pos (fun n => Class.sup _ (h.const n) (h'.const n)) (fun n => Class.sup _ (h.field n) (h'.field n)) <|
    (h.tendsto.add h'.tendsto).congr fun n => by
      have a := rk_sup_add_inf (W n) (W' n); have b := rk_sup_add_inf (Y n) (Z n)
      rw [(d n).eq_bot] at a; rw [((d n).mono (l n) (l' n)).eq_bot] at b
      rw [← add_div, Pi.sup_apply, Pi.sup_apply, excess_of_ge₂ (l n), excess_of_ge₂ (l' n), excess_of_ge₂ (sup_le_sup (l n) (l' n))]
      congr 1; linarith
  obtain ⟨ρ, r⟩ := s.hasClass fun i => ⟨_, fun Λ => (le_of_tendsto_of_tendsto' (s.tendsto_tiltHt i Λ.cast_nonneg)
    ((h.tendsto_tiltHt i Λ.cast_nonneg).add (h'.tendsto_tiltHt i Λ.cast_nonneg)) fun n => by
      have := h.pos n; have := 𝓕.unit_pos n
      rw [← add_div, ← add_div, inf_of_le_right (l n), inf_of_le_right (l' n), inf_of_le_right (sup_le_sup l l' n), Pi.sup_apply,
        ((𝓕.term n).height i).emb.map_sup (h.field n) (h'.field n)]
      grw [tiltHt_sup_le (by positivity)]).trans (add_le_add (h.tilt_le i Λ) (h'.tilt_le i Λ))⟩
  suffices ξ + η = ρ from this ▸ r
  apply le_antisymm
  · obtain ⟨α, β, a, b, le⟩ := r.pieces h.const le_sup_left
    obtain ⟨_, m, b⟩ := b.generating h'.const h'.field le_sup_right (funext fun n => by
      change W' n ⊓ Z n = W' n ⊓ (Y n ⊔ Z n ⊔ W n)
      rw [sup_right_comm, sup_of_le_right (l n), sup_comm, inf_comm _ (_ ⊔ _), sup_inf_assoc_of_le _ (l' n), (d n).eq_bot]; simp [l' n]) (by order)
    have a := a.congr h.field <| funext fun n => by
      change W n ⊓ Y n = W n ⊓ (Y n ⊔ Z n)
      rw [inf_comm _ (_ ⊔ _), sup_inf_assoc_of_le _ (l n), ((d n).mono_right (l' n)).symm.eq_bot]; simp [l n]
    grw [h.unique a, h'.unique b, m, le]
  have := sum_cls_nonneg (𝓕 := 𝓕) (X := ![system W Y, system W' Z, system (W ⊔ W') (Y ⊔ Z)]) (p := ![_, _, _])
    (q := ![corank 𝓕 u W Y, corank 𝓕 u W' Z, -corank 𝓕 u (W ⊔ W') (Y ⊔ Z)])
    (t := Fin.forall_fin_succ.2 ⟨h.tendsto, Fin.forall_fin_two.2 ⟨h'.tendsto, s.tendsto.neg⟩⟩) (by simp [Fin.sum_univ_three, e])
    (Fin.forall_fin_succ.2 ⟨fun z => h.rational (h.nonneg.lt_of_ne' z), Fin.forall_fin_two.2 ⟨fun z => h'.rational (h'.nonneg.lt_of_ne' z),
      fun z => r.rational (r.nonneg.lt_of_ne' (neg_ne_zero.1 z))⟩⟩) (.of_forall fun n M m Λ p => ?_)
    (.of_forall fun n => by simpa [Fin.forall_fin_succ, system] using ⟨h.const n, h'.const n, s.const n⟩)
  · simpa [Fin.sum_univ_three, h.eq, h'.eq, r.eq] using this
  have a : (sys (W n ⊔ W' n) (Y n ⊔ Z n) * M).raw (𝓕.const n) Λ ≤ (sys (W n) (Y n) * M).raw (𝓕.const n) Λ + (sys (W' n) (Z n) * M).raw (𝓕.const n) Λ := by
    obtain ⟨P, B, S, o₁, o₂, o₃, o₄, x, y, rfl⟩ := M.exists_apart₄ (W n) (Y n) (W' n) (Z n)
    rw [sys_mul o₁ o₂ x y, sys_mul o₃ o₄ x y, sys_mul (Class.sup _ o₁ o₃) (Class.sup _ o₂ o₄) x y, (On.indep_compl o₁ x).sup_inf (On.indep_compl o₃ x)]
    simp only [Sys.raw_sys_eq_unnormalisedHull]
    exact (unnormalisedHull_sup_le p ..).trans (add_le_add (unnormalisedHull_mono p le_rfl le_rfl (by order)) (unnormalisedHull_mono p le_rfl le_rfl (by order)))
  have := div_nonneg (div_nonneg (sub_nonneg.2 a) m.pos.le) (h.pos n).le
  rw [sub_div, add_div, ← Sys.excess_mul_hull_mul (h.const n) m p, ← Sys.excess_mul_hull_mul (h'.const n) m p,
    ← Sys.excess_mul_hull_mul (N := W n ⊔ W' n) (s.const n) m p] at this
  exact this.trans_eq (by simp [Fin.sum_univ_three, system]; ring)

theorem mul (h' : HasClass 𝓕 u' W' Z η) (o : Lies S W Y) (o' : Lies Sᶜ W' Z) :
    HasClass 𝓕 (u * u') (W ⊓ W') (Y ⊔ Z) (corank 𝓕 u' W' Z • ξ + corank 𝓕 u W Y • η) := by
  have ⟨s, e⟩ := h.toIsSubspace.mul h'.toIsSubspace o o'
  refine ⟨s, fun p => ?_, ?_⟩
  · rw [e] at p
    exact system_mul o o' ▸ (h.rational (pos_of_mul_pos_left p h'.nonneg)).mul (h'.rational (pos_of_mul_pos_right p h.nonneg))
  rw [e, ← h.eq, ← h'.eq]
  obtain z | p := h.nonneg.eq_or_lt'
  · simp [z]
  obtain z | q := h'.nonneg.eq_or_lt'
  · simp [z]
  rw [system_mul o o', cls_mul (h.rational p) (h'.rational q)]; module

end HasClass

theorem IsSubspace.of_mul (h : IsSubspace 𝓕 u W Y) (h' : HasClass 𝓕 u' W' Z 0) (one : corank 𝓕 u' W' Z = 1) (o : Lies S W Y) (o' : Lies Sᶜ W' Z)
    (m : HasClass 𝓕 (u * u') (W ⊓ W') (Y ⊔ Z) ξ) : HasClass 𝓕 u W Y ξ := by
  have a : HasClass 𝓕 u W Y _ := ⟨h, fun p => Rational.of_mul (system_mul o o' ▸ m.rational (by rwa [(h.mul h'.toIsSubspace o o').2, one, mul_one]))
    (h.over p) (h'.over (by simp [one])), rfl⟩
  simpa [m.unique (a.mul h' o o'), one] using a

end
end Maass.Varieties.Printed.Sheaves
