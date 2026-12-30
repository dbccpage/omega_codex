import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.ThreeCircles
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.IntegratedBernstein

noncomputable section
namespace SteinbergForms.Canonical.Graph
open GaussianFoundations Maass RankTwoForms Filter Topology Set Filling SteinbergForms.Atom
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Shtuka)
open scoped MatrixGroups NNReal Pointwise

variable [SteinbergRankThree.Datum] {m r : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]}

def between {B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]} (h : B * A = 1) (k : SL(m + 1, ℚ_[ℓ])) : SL(m + 1, ℚ_[ℓ]) :=
  ⟨A * k.1 * B, by rw [Matrix.det_mul_comm, ← mul_assoc, h, one_mul]; exact k.2⟩

theorem between_between {B} (h : B * A = 1) (g : A * B = 1) (k) : between g (between h k) = k :=
  Subtype.ext (show B * (A * k.1 * B) * A = k.1 by rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one])

theorem continuous_between {B} (h : B * A = 1) : Continuous (between h) :=
  continuous_induced_rng.2 ((continuous_const.matrix_mul (continuous_matrix Ergodic.continuous_entry)).matrix_mul continuous_const)

def conjugate (d : A.det ≠ 0) : SL(m + 1, ℚ_[ℓ]) ≃ₜ* SL(m + 1, ℚ_[ℓ]) where
  toFun := between (A.nonsing_inv_mul d.isUnit)
  invFun := between (A.mul_nonsing_inv d.isUnit)
  left_inv := between_between _ _
  right_inv := between_between _ _
  map_mul' k l := Subtype.ext (show A * (k.1 * l.1) * A⁻¹ = A * k.1 * A⁻¹ * (A * l.1 * A⁻¹) by simp only [mul_assoc, A.nonsing_inv_mul_cancel_left _ d.isUnit])
  continuous_toFun := continuous_between _
  continuous_invFun := continuous_between _

theorem conjugate_mul (d : A.det ≠ 0) (k : SL(m + 1, ℚ_[ℓ])) : A * k.1 = (conjugate d k).1 * A := (A.nonsing_inv_mul_cancel_right _ d.isUnit).symm

theorem conjugate_smul (d : A.det ≠ 0) (k : SL(m + 1, ℚ_[ℓ])) (z : Pt (m + 1)) : A • k • z = conjugate d k • A • z := by
  simp only [Shtuka.sl_smul, smul_smul, conjugate_mul d]

theorem eventually_isCongruentToOne (t) : ∀ᶠ k : SL(m + 1, ℚ_[ℓ]) in 𝓝 1, IsCongruentToOne₂ t k.1 := eventually_all.2 fun i => eventually_all.2 fun j =>
  ((((Ergodic.continuous_entry i j).sub (continuous_const (y := (1 : Matrix _ _ ℚ_[ℓ]) i j))).nnnorm).tendsto' 1 0 (by simp)).eventually_le_const (Leaf.negPower_pos t)

theorem eventually_mem_of_slim {N : Set SL(m + 1, ℚ_[ℓ])} (h : N ∈ 𝓝 1) : ∀ᶠ r : ℕ in atTop, ∀ k : SL(m + 1, ℚ_[ℓ]), IsCongruentToOne₂ r k.1 → k ∈ N := by
  filter_upwards [eventually_level (a := 1) (by simp) h, eventually_ge_atTop 3] with r ⟨U, l, h⟩ big k s
  have c : Close r (.torsion _ 1 : Pt (m + 1)) := fun i j => by simpa [gap, Shtuka.torsion] using Tight.zero
  simp only [one_smul] at h
  exact l ((h c).1 ((c.smul_iff big).2 s))

variable {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b} {c : ℝ≥0}
  {Ω W : Set (G × SL(m + 1, ℚ_[ℓ]))} {x y : Y.Pt} {s : ℝ}

namespace Centre
variable (C : Centre m r 𝒰 out c Y.disc) (γ : SL(m + 1, ℚ_[ℓ]))

theorem det_move : (C.A * γ⁻¹.1).det = C.A.det := by rw [Matrix.det_mul, γ⁻¹.2, mul_one]

def move : Centre m r 𝒰 out c Y.disc :=
  { C with A := C.A * γ⁻¹.1, det := C.det_move γ ▸ C.det, near := by rw [det_move]; exact C.near, tiny := by rw [det_move]; exact C.tiny }

theorem move_smul (z : Pt (m + 1)) : (C.move γ).A • z = C.A • γ⁻¹ • z := mul_smul ..

omit [IsTopologicalGroup G] in
theorem exists_offset (cpt : IsCompact Ω) (h : x ∈ C.tubes Ω y s) :
    ∃ u ∈ Ω, Tendsto (fun i => (Y.pt y i).1⁻¹ * (Y.pt x i).1) 𝒰 (𝓝 u.1) ∧ ∀ᶠ i in 𝒰, (Y.pt x i).2 ∈ C.tube i u.2 s := by
  obtain ⟨v, h⟩ := Eventually.choice h
  obtain ⟨u, mem, lim⟩ := exists_tendsto cpt (h.mono fun _ => And.left)
  refine ⟨u, mem, lim.fst_nhds.congr' (h.mono fun _ h => by simp [h.2.1]), ?_⟩
  filter_upwards [h, (lim.snd_nhds.const_mul u.2⁻¹).eventually (p := (IsCongruentToOne₂ r ·.1)) (by rw [inv_mul_cancel]; exact eventually_isCongruentToOne _)] with i ⟨_, _, h⟩ k
  exact ⟨h.1, by simpa only [← Shtuka.sl_smul, mul_smul, smul_inv_smul] using (h.2.1.smul_iff C.big).2 k, h.2.2⟩

theorem spot_tubes {w} (cpt : IsCompact Ω) (spot : Spot r Y C.A y w) (h : x ∈ (C.move w.2).tubes Ω y s) :
    ∃ u ∈ Ω, ∃ k : SL(m + 1, ℚ_[ℓ]), C.A * k.1 = u.2.1 * C.A ∧ Spot r Y C.A x (w * (u.1, k)) := by
  obtain ⟨⟨g, u⟩, mem, lim, h⟩ := exists_offset _ cpt h
  obtain ⟨k, rfl⟩ := (conjugate C.det).surjective u
  refine ⟨_, mem, k, conjugate_mul _ k, by simpa using spot.leaf.mul lim, h.mono fun i h => ?_⟩
  rw [Prod.snd_mul, mul_inv_rev, mul_smul, conjugate_smul C.det, ← move_smul, map_inv]; exact h.2.1

theorem patch_subset (slim : ∀ u ∈ Ω, IsCongruentToOne₂ 3 (conjugate C.det u.2).1) (h : ∀ᶠ i in 𝒰, Y.pt x i ∈ C.patch Ω y γ i) :
    x ∈ (C.move γ).tubes (Prod.map id (conjugate C.det) '' Ω) y 1 := by
  have inside : ∀ᶠ i in 𝒰, ∀ z ∈ C.ball i (1 / 3), ∀ j, C.period i j z ≤ Leaf.pw ((2 + 1) / 10) := uniformly fun _ h => eventually_all.2 fun j =>
    C.central.cross_like (C.of_ball h) (C.like h) (by norm_num) _ _ _ _ (by norm_num)
  change ∀ᶠ i in _, _
  filter_upwards [h, inside, C.ball_smul (s := 1 / 3) (t := 39 / 100)] with i ⟨u, mem, z, hz, e⟩ inside ball
  replace ball := ball z hz.1 u.2 _ (slim u mem) (conjugate_mul ..)
  have := And.intro (C.ball_anti (s := 10⁻¹) (by norm_num) ball) (And.intro hz.2 (inside _ ball))
  refine e ▸ ⟨_, mem_image_of_mem _ mem, rfl, ?_⟩
  simp only [tube, Centre.ball, dist, period, mem_ofPred_eq, move_smul, mul_smul, inv_smul_smul, Shtuka.base_sl_smul, Prod.map_snd, ← Shtuka.sl_smul] at this ⊢
  exact ⟨this.1, by rw [conjugate_smul C.det, inv_smul_smul]; exact hz.2, this.2.2⟩

end Centre

theorem exists_meets (p : 0 < c) (cpt : IsCompact Ω) (big : IsCompact W) (thick : ∀ u ∈ Ω, ∀ k : SL(m + 1, ℚ_[ℓ]), IsCongruentToOne₂ r k.1 → (1, k) * u ∈ W)
    (slim : ∀ u ∈ Ω, IsCongruentToOne₂ 3 u.2.1 ∧ IsCongruentToOne₂ 3 u.2⁻¹.1) {U : Set G} (nhd : U ∈ 𝓝 1) (a) : ∃ S : Finset _, ↑S ⊆ W ∧ ∀ (y) (C : Centre m r 𝒰 out c Y.disc), 1 ≤ ‖C.A.det‖ →
      (∀ i, C.y i = C.A • (Y.pt y i).2) → ∀ᶠ s in atTop, ∀ x ∈ C.tubes Ω y (20 * s), ∃ u ∈ S, Meets Y U a s (Y.toric.move u y) x := by
  classical
  obtain ⟨S, H⟩ := exists_cover (𝒰 := 𝒰) (out := out) (D := Y.disc) m r p a
  choose F sub cover using fun k => (big.inter_right (isClosed_eq continuous_snd (continuous_const (y := k)))).elim_nhds_subcover (fun u => {v | u.1⁻¹ * v.1 ∈ interior U})
    fun u _ => (isOpen_interior.preimage (by fun_prop)).mem_nhds (by simpa [mem_interior_iff_mem_nhds])
  refine ⟨S.biUnion F, fun u h => (Finset.mem_biUnion.1 h).elim fun k h => (sub k u h.2).1, fun y C det e => (H C det).mono fun s H x h => ?_⟩
  obtain ⟨u, mem, lim, h⟩ := C.exists_offset cpt h
  obtain ⟨k, hk, near, h⟩ := H _ _ (slim u mem).1 (slim u mem).2 h
  obtain ⟨v, hv, o⟩ := mem_iUnion₂.1 (cover k ⟨thick u mem _ near, by simp⟩)
  refine ⟨v, Finset.mem_biUnion.2 ⟨k, hk, hv⟩, ?_⟩
  filter_upwards [h, (lim.const_mul v.1⁻¹).eventually_mem (s := U) (by simpa [mem_interior_iff_mem_nhds] using o)] with i h l
  rw [e, Shtuka.translate_smul, inv_smul_smul' C.det] at h
  rw [Y.pt_move, (sub k v hv).2]; exact ⟨by simpa [mul_assoc] using l, h⟩

end SteinbergForms.Canonical.Graph
