import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.ConfinedSectionBound02
import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.MaximumPrinciple
import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.Main

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Potential MeasureTheory
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open Stokes (coords)
open scoped MatrixGroups Pointwise NNReal
variable [SteinbergRankThree.Datum] {m : ℕ} {A : Leaf.Annulus} {V : Finset Rim} {μ ν w : ℝ} {b : Rim →₀ ℝ} {z : Pt (m + 1)} {B U : Set (Pt (m + 1))} {c : ℝ≥0}

def pole (m : ℕ) (w : ℝ) : Divisor (m + 1) := ∑ k, .single (.coord k 0) w

open Classical in
def weight (w : ℝ) (b : Rim →₀ ℝ) (z : Pt (m + 1)) : ℝ :=
  if Roots.log z.base = 0 then 0 else ∑ k, w * -lg (z.wall k (Pi.single 0 1)) + b.sum fun c e => e * lg (c.size z.base)

theorem weight_smul (γ : SL(m + 1, ℚ_[ℓ])) (z : Pt (m + 1)) : weight w b (γ • z) = weight w b z := by
  by_cases h : Roots.log z.base = 0; exacts [by simp [weight, h], by simp [weight, h, Shtuka.wall_sl_smul h]]

@[simp] theorem deg_pole (k) : Divisor.deg (pole m w) k = w := by fin_cases k <;> simp [pole, Wall.coord, Divisor.deg]

theorem pole_mem : pole m w ∈ Stokes.poles (coords m) := sum_mem fun _ _ => Stokes.single_mem ..

theorem bound_eq (p : 0 < c) (i : z ∈ A.zone ν (coords m) c) (o : Roots.log z.base ≠ 0) : (Stokes.gauss m).bound (pole m w) b z = pw (-weight w b z) := by
  simp only [Stokes.bound_eq o (fun l j => p.trans_le (i.2 l j)) pole_mem, weight, o, ↓reduceIte, neg_add, pw_add, Finsupp.sum, Finsupp.prod]
  congr 1; · simp [pole, Stokes.low, Wall.coord, add_comm]
  rw [← Finset.sum_neg_distrib, Stokes.power_sum₂]
  congr! 1 with r; rw [mul_comm, ← neg_mul, ← negPower_rpow, powNeg_neg_log (a := r.size z.base) ((negPower_pos _).trans_le le_sup_right).ne']

variable (A ν b) in
def Convex : Prop := ∀ c, b c < 0 → ∀ y ∈ A.set ν, pw c.depth ≤ ‖y - c.centre‖₊

theorem Plain.isWeight (h : Plain U) (i : A.Inner ν (coords m) U) (p : 0 ≤ w) (k : Convex A ν b) : IsWeight U (weight w b) := by
  obtain ⟨bd, r, q, l⟩ := i
  refine ((IsWeight.sum _ fun k _ => (h.isWeight_wall ⟨r, q, fun z i => (l i).2 _ (Stokes.coord_mem k 0)⟩).const_mul p).add (.sum _ fun c _ => ?_)).congr
    fun z i => (ite_eq_right (bd.log_ne i)).symm
  obtain p | n := le_or_gt 0 (b c); · exact (isWeight_size bd c).const_mul p
  obtain ⟨f, a, e⟩ := leading_dist bd c.centre
  obtain ⟨C, o, hi⟩ := a.exists_le
  have ab : Above U (‖f ·‖₊) := ⟨_, negPower_pos _, fun z i => (k c n _ (l i).1).trans (e z).ge⟩
  have inv : Above U (‖f⁻¹ ·‖₊) := ⟨C⁻¹, inv_pos.2 o, fun z m => by simpa only [Pi.inv_apply, nnnorm_inv] using inv_anti₀ (ab.pos m) (hi z m)⟩
  exact ((IsWeight.of_nef ((Gens.single (a.inv ab)).nef inv).exists.choose_spec inv).const_mul (neg_pos.2 n).le).congr fun z i => by simp [e, Rim.size, k c n _ (l i).1]

theorem weight_eq_rise (o : Roots.log z.base ≠ 0) (c : Rim) :
    weight w b z = weight 0 (b.erase c) z - b c * c.depth + Schwarz.rise (Stokes.gauss m) c (·.elim (b c) fun _ => w) z := by
  have : c.size z.base ≠ 0 := ((negPower_pos _).trans_le le_sup_right).ne'
  simp only [weight, o, ↓reduceIte, ← Finsupp.add_sum_erase' b c (fun c e => e * lg (c.size z.base)) (by simp), Schwarz.rise, Fintype.sum_option, Rim.side, Option.elim,
    Grids.growth, Stokes.metric_gauss o, Vertex.nnnorm_form _ o, log_div₂ this (pw_ne_zero _)]
  simp [Stokes.gauss, show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) 0 = Pi.single 0 1 from funext fun _ => Matrix.one_eq_pi_single]; ring

theorem maximum (A : Leaf.Annulus) {Γ : Set SL(m + 1, ℚ_[ℓ])} (co : ∃ D, IsCompact D ∧ ∀ g, ∃ γ ∈ Γ, γ * g ∈ D) (h : Bounded U) (pμ : 0 < μ) :
    ∃ B ⊇ U, Bounded B ∧ ∀ 𝒜 ∈ fine B, ∃ C ≥ 0, ∀ Θ : ℝ, ∀ c > 0, ∀ E > 0, ∃ c' ∈ Ioc 0 c, ∀ {V b w t} {F : Rim → _} {f : Pt (m + 1) → ℝ} {L},
      Suits A V μ A V b → (∀ c ∈ V, Grids.Primitive (F c)) → (∀ γ ∈ Γ, ∀ z, f (γ • z) = f z) →
      (∀ P ∈ 𝒜, P ⊆ A.zone 0 (coords m) c' → Rough P (fun z => f z + t * weight w b z) E) → (∀ z, f z ≤ L + Θ) →
      (∀ z ∈ B ∩ A.zone 0 (coords m) c', z.base ∉ A.set μ ∨ (∃ c ∈ V, z ∈ ((Stokes.gauss m).over c).piece (F c) 0) → f z ≤ L) → ∀ z ∈ U ∩ A.zone 0 (coords m) c, f z ≤ L + C * E := by
  classical
  obtain ⟨B, sub, bd, H⟩ := Schwarz.invariant (Stokes.gauss m) A co h
  refine ⟨B, sub, bd, fun 𝒜 fine => (H 𝒜 fine).imp fun C => .imp_right fun H Θ c p E e => (H (coords m) Θ c p E e).imp fun c' ⟨p, H⟩ => ⟨p, ?_⟩⟩
  intro V b w t F f L S prim inv rough top low
  choose! Ψ toric same using show ∀ c ∈ b.support, ∃ Ψ ∈ (Stokes.gauss m).toric A (A.edges ∪ V.image fun c => (c.centre, c.depth)) (coords m),
      ∀ z : Pt (m + 1), z.base ∈ A.set 0 → Ψ z = lg (c.size z.base) from fun c i => by
    obtain k | k | k := S.flat c i
    · exact ⟨_, Submodule.subset_span (.inr (.inr (.inr ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ k), rfl⟩))), fun _ _ => rfl⟩
    · exact ⟨_, Submodule.subset_span (.inr (.inr (.inl ⟨c.centre, fun i => by simpa using k _ i, rfl⟩))), fun z i => congrArg _ (max_eq_left (k _ i)).symm⟩
    · exact ⟨_, Submodule.smul_mem _ (-c.depth : ℝ) (Submodule.subset_span (.inl rfl)), fun z i => by simp [Rim.size, k _ i]⟩
  refine H _ (∏ c ∈ V, F c) f L Finset.subset_union_left (by simpa [Grids.Primitive, Finset.prod_eq_zero_iff] using prim) (fun γ i z _ => inv γ i z) _
    (Submodule.smul_mem _ t (add_mem (sum_mem (t := .univ) fun k _ => Submodule.smul_mem _ w (Submodule.subset_span (.inr (.inl ⟨_, Stokes.coord_mem k 0, rfl⟩))))
      (sum_mem fun c i => Submodule.smul_mem _ (b c) (toric c i)))) (fun P i _ l => (rough P i fun _ j => (l j).2).congr fun z j => ?_)
    fun z i => ⟨top z, fun ⟨e, k, p, j⟩ => low z i ((Finset.mem_union.1 k).imp (fun k n => ?_) fun k => ?_)⟩
  · simp +contextual [-Finsupp.mem_support_iff, weight, bd.log_ne (l j).1, Vertex.green, Stokes.metric_gauss, Finsupp.sum, fun c i => same c i z (l j).2.1, mul_add]
    ring
  · have : ‖z.base - e.1‖₊ = pw e.2 := (Grids.centre_eq ⟨(Stokes.gauss m).basis, (Stokes.gauss m).height, e.1, e.2, p⟩ z).trans (by simpa using j.2.1 none)
    obtain rfl | k := Finset.mem_insert.1 k
    exacts [pμ.not_ge (by simpa using this.ge.trans n.1), pμ.not_ge (by simpa using (n.2 e k).trans this.le)]
  · obtain ⟨c, n, rfl⟩ := Finset.mem_image.1 k
    exact ⟨c, n, Grids.piece_dvd _ (Finset.dvd_prod_of_mem F n) j⟩

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G] [MeasureSpace G]
  (L : Setting K (m + 1) Γ G) (O : Set G) (𝒬 : Set (Problem K (m + 1) G))

variable (A ν B) in
structure Atlas where
  small : Set (Set (Pt (m + 1)))
  fine : small ∈ fine B
  hull : Set (Pt (m + 1))
  bounded : Bounded hull
  charts : ℝ≥0 → Set (Set (Pt (m + 1)))
  finite (c : ℝ≥0) : (charts c).Finite
  plain : ∀ c > 0, ∀ U ∈ charts c, Plain U ∧ A.Inner ν (coords m) U ∧ U ⊆ hull
  covers : ∀ c > 0, B ∩ A.zone 0 (coords m) c ⊆ ⋃₀ charts c
  reach : ∀ c > 0, ∀ P ∈ small, P ⊆ A.zone 0 (coords m) c → ∀ g, ∃ γ, L.toG γ * g ∈ O ∧ ∃ U ∈ charts c, ∀ᶠ z in around P, L.toSL γ • z ∈ U
  const : ℝ
  controls (Y) : Bounded Y → ∀ᶠ C in atTop, ∀ Q ∈ 𝒬, ∀ c > 0, ∀ Y' ⊆ Y, Controls L Q O (charts c) Y' C const

variable {L O 𝒬}

theorem singleton_fine {𝒜} (h : 𝒜 ∈ fine B) (i : z ∈ B) : {z} ∈ 𝒜 := let ⟨_, n, h⟩ := fine_iff.1 h; h z i _ fun _ e => e ▸ close_refl i n

theorem Uniform.nonempty_atlas {𝒟} (h : Uniform L.toG L.toSL 𝒟 𝒬) (dom : ∀ z : Pt (m + 1), z.base ∈ A.set ν → z ∈ 𝒟) (neg : ν < 0) (op : IsOpen O) (ne : O.Nonempty)
    (win : O ⊆ L.window) (bd : Bounded B) : Nonempty (Atlas A ν B L O 𝒬) := by
  obtain ⟨D, cD, co⟩ := L.cocompact op ne
  replace cD := cD.insert 1
  obtain ⟨𝒰, C₀, fin, plain, fine, ctl⟩ := h.exists_controls win (bd.compact_smul cD)
  choose! Ω sub plain' cover inner using fun U (u : U ∈ 𝒰) (c : ℝ≥0) (p : 0 < c) =>
    (plain U u).exists_zone A (coords m) (μ := ν / 2) (ν := ν) (by linarith) (half_pos p)
  obtain ⟨N, n, fine⟩ := fine_iff.1 fine
  have key : ∀ᶠ P in Potential.fine B, ∀ c > 0, P ⊆ A.zone 0 (coords m) c → ∀ d ∈ insert 1 D, ∃ U ∈ (Ω · c) '' 𝒰, ∀ᶠ z in around P, d • z ∈ U := by
    filter_upwards [fine_around (fine_of (close_smul bd cD n)), fine_bounded bd] with P ⟨T, t, x, i, k⟩ bP c p l d j
    obtain ⟨U, u, a⟩ := fine _ (smul_mem_smul j i) (d • T) (forall_mem_image.2 fun z i => k z i d j)
    refine ⟨_, ⟨U, u, rfl⟩, ?_⟩
    filter_upwards [t, around_base bP (fun z i => (l i).1) (by linarith : ν / 2 < 0),
      (coords m).eventually_all.2 fun k j => (slow_wall bP k.1 k.2).gt (fun z i => (l i).2 k j) (half_lt_self p)] with z i base walls
    have j := subset_of_around a (smul_mem_smul_set i)
    exact cover U u c p ⟨j, by simpa, fun k i => (walls k i).le.trans (Shtuka.wall_sl_smul (by simpa using (plain U u).affinoid.bounded.log_ne j) ..).ge⟩
  refine ⟨_, key, _, bounded_sUnion fin fun U u => (plain U u).affinoid.bounded, fun c => (Ω · c) '' 𝒰, fun _ => fin.image _,
    fun c p => forall_mem_image.2 fun U u => ⟨plain' U u c p, inner U u c p, (sub U u c p).trans (subset_sUnion_of_mem u)⟩, fun c p z i => ?_, fun c p P k l g => ?_, C₀,
    fun Y b => (ctl Y b).mono fun C h Q q c p Y' l V v γ g i z j a b => h Q q _ ?_ V v γ g i z j a (l b)⟩
  · exact (singleton_fine key i.1 c p (singleton_subset_iff.2 i.2) 1 (.inl rfl)).imp fun _ => .imp_right fun h => by simpa using subset_of_around h
  · obtain ⟨γ, a, b⟩ := co g 1
    exact ⟨γ, a, k c p l _ (.inr (by simpa using b))⟩
  · exact forall_mem_image.2 fun U u => ⟨let ⟨_, _, _, l⟩ := inner U u c p; fun z i => dom z (l i).1, U, u, sub U u c p⟩

end SteinbergForms.Filling.Chow
