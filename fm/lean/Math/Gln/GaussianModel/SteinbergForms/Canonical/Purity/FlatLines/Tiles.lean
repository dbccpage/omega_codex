import Gln.GaussianModel.SteinbergForms.Model.CartanDecomposition
import Gln.GaussianModel.SteinbergForms.Model.Group
import Gln.GaussianModel.SteinbergForms.Variety.Cell

namespace SteinbergForms.Canonical.Folding.Flats
open Maass Filter Topology Finset
open scoped Pointwise

section
variable {G : DimGroup} {O V : Set G} {ψ : Cell G} {ℛ : RealFactor G} {t : Width}

def Tiled (O : Set G) (ψ : Cell G) : Prop := ∃ (α : Type) (_ : Fintype α) (u : α → G) (χ : Cell G),
  χ.supp ⊆ O ∧ χ.peak ≤ ψ.peak ∧ Fintype.card α * χ.area ≤ ψ.area ∧ ψ ≤ univ.sup (u · • χ)

theorem Tiled.scale (h : Tiled O ψ) (p : t.Pos) : Tiled O (t • ψ) := by
  obtain ⟨α, _, u, χ, s, l, a, c⟩ := h
  refine ⟨α, ‹_›, u, t • χ, (χ.supp_scale_subset t).trans s, ?_, ?_, Cell.le_def.2 fun g b m => by simpa [p] using c (Cell.mem_scale.1 m).2⟩
  · simp only [Cell.peak_scale p]; exact fun i => mul_le_mul_of_nonneg_left (l i) (p i).le
  simp only [Cell.area_scale p]; nlinarith [G.vol_pos p]

variable (ℛ) in
structure Level (V : Set G) extends OpenSubgroup G where
  real (r) : ℛ.incl r ∈ toSubgroup
  small {u} : u ∈ toSubgroup → ℛ.proj u = 1 → u ∈ V

namespace Level
variable (W : Level ℛ V) (c : IsCompact V) {u g : G}

theorem exists_eq (m : u ∈ W.toSubgroup) : ∃ x ∈ W.toSubgroup, ℛ.proj x = 1 ∧ x * ℛ.incl (ℛ.proj u) = u :=
  ⟨u * (ℛ.incl (ℛ.proj u))⁻¹, mul_mem m (inv_mem (W.real _)), by simp, by simp⟩

def cell (ψ : Cell G) : Cell G where
  carrier := {p | p.1 ∈ W.toSubgroup ∧ (ℛ.incl (ℛ.proj p.1), p.2) ∈ ψ}
  isOpen' := (W.isOpen.preimage continuous_fst).and (ψ.isOpen.preimage (by fun_prop))
  bounded' := ⟨_, (c.prod ψ.isCompact).image (f := fun z => (z.1 * z.2.1, z.2.2)) (by fun_prop), fun _ h =>
    let ⟨x, m, o, e⟩ := W.exists_eq h.1; ⟨(x, _), ⟨W.small m o, subset_closure h.2⟩, Prod.ext e rfl⟩⟩
  pos' h := Cell.pos h.2
  lower' {u a _} m p l := ⟨W.isClosed.closure_subset (map_mem_closure (x := (u, a)) continuous_fst m fun _ h => h.1),
    Cell.mem_of_lt (a := a) (map_mem_closure (f := fun p : G × Width => (ℛ.incl (ℛ.proj p.1), p.2)) (x := (u, a)) (by fun_prop) m fun _ h => h.2) p l⟩

@[simp] theorem mem_cell {a} : (u, a) ∈ W.cell c ψ ↔ u ∈ W.toSubgroup ∧ (ℛ.incl (ℛ.proj u), a) ∈ ψ := .rfl

theorem supp_conj {A} (k : IsCompact A) (o : ℛ.proj g = 1) (l : ∀ x ∈ W.toSubgroup, ℛ.proj x = 1 → g⁻¹ * x * g ∈ A) :
    (g⁻¹ • (W.cell c ψ).about g).supp ⊆ A * ψ.supp := by
  refine (Cell.supp_subset_iff (k.mul ψ.isCompact_supp).isClosed).2 fun u a m => ?_
  simp only [Cell.mem_translate, Cell.mem_about, mem_cell, inv_inv] at m
  obtain ⟨x, i, z, e⟩ := W.exists_eq m.1
  refine ⟨_, l x i z, _, Cell.mem_supp m.2, ?_⟩
  beta_reduce
  rw [mul_assoc _ g, (ℛ.commute o _).eq, mul_assoc g⁻¹, ← mul_assoc x, e]; group

end Level

theorem frequently_tiled (levels : ∀ V ∈ 𝓝 (1 : G), Nonempty (Level ℛ V)) (o : O ∈ 𝓝 1) : ∃ᶠ ψ in G.thin, ∀ g, ℛ.proj g = 1 → Tiled O (ψ.about g) := by
  refine (((((𝓝 (1 : G)).basis_sets.smallSets.comap _).inf (Metric.nhds_basis_closedBall.comap _)).inf_principal _).frequently_iff).2 ?_
  rintro ⟨N, δ⟩ ⟨n, p⟩
  obtain ⟨V, v, c, mul⟩ : ∃ V ∈ 𝓝 (1 : G), IsCompact V ∧ V * V ⊆ O ∩ N := by
    obtain ⟨A, a, h⟩ := exists_nhds_one_split (inter_mem o n)
    obtain ⟨V, v, l, c⟩ := local_compact_nhds a
    exact ⟨V, v, c, Set.mul_subset_iff.2 fun x a y b => h x (l a) y (l b)⟩
  obtain ⟨α, a, one, small, low⟩ : ∃ (α : Cell G) (a : _), (1, a) ∈ α ∧ α.supp ⊆ V ∧ ‖α.peak‖ ≤ δ := by
    obtain ⟨A, a, h⟩ := exists_nhds_split_inv v
    obtain ⟨α, z, s, l⟩ := (Cell.thin_ne_zero.and ((Cell.thin_support a).and (Cell.tendsto_peak_thin.eventually_mem (Metric.closedBall_mem_nhds _ p)))).exists
    obtain ⟨u, a, m⟩ := Cell.ne_zero.1 z
    exact ⟨α.about u⁻¹, a, by simpa, fun x k => by simpa using h _ (s ((Cell.supp_about_eq ..).le k)) u (s (Cell.mem_supp m)), by simpa using l⟩
  obtain ⟨W⟩ := levels V v
  have supp {A} (W : Level ℛ A) (k g o l) := (W.supp_conj (ψ := α) (g := g) k c o l).trans ((Set.mul_subset_mul_left small).trans mul)
  refine ⟨W.cell c α, ⟨⟨?_, ?_⟩, Cell.ne_zero.2 ⟨1, a, by simpa⟩⟩, fun g o => ?_⟩
  · exact (Cell.supp_subset (Cell.le_def.2 (by simp +contextual))).trans ((supp W c 1 (map_one _) fun _ a b => by simpa using W.small a b).trans Set.inter_subset_right)
  · refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg p.le).2 fun i => le_trans ?_ ((norm_le_pi_norm _ i).trans low))
    simp only [Real.norm_of_nonneg (Cell.peak_nonneg ..)]
    exact Cell.peak_apply_le (by simp) fun _ _ m => Cell.le_peak m.2 i
  obtain ⟨A, near, sub, k⟩ := local_compact_nhds (inter_mem W.mem_nhds_one (Continuous.tendsto' (f := fun x => g⁻¹ * x * g) (by fun_prop) 1 1 (by simp) v))
  obtain ⟨Z⟩ := levels A near
  have le : Z.toSubgroup ≤ W.toSubgroup := fun u m => let ⟨x, m, o, e⟩ := Z.exists_eq m; e ▸ mul_mem (sub (Z.small m o)).1 (W.real _)
  have := QuotientGroup.discreteTopology Z.isOpen
  let s : Set (G ⧸ Z.toSubgroup) := QuotientGroup.mk '' {x | x ∈ W.toSubgroup ∧ ℛ.proj x = 1}
  have : Fintype s := ((c.image QuotientGroup.continuous_mk).finite_of_discrete.subset (Set.image_mono fun _ h => W.small h.1 h.2)).fintype
  choose u mem eq using fun x : s => x.2
  have tile (x y a) : (y, a) ∈ u x • Z.cell k α ↔ x.1 = y ∧ (ℛ.incl (ℛ.proj y), a) ∈ α := by simp [← eq, QuotientGroup.eq, (mem x).2]
  refine ⟨s, this, (u · * g), _, (supp Z k g o fun _ a b => (sub (Z.small a b)).2).trans Set.inter_subset_left, ?_, ?_, Cell.le_def.2 fun y a m => ?_⟩
  · simpa using Cell.peak_mono (ψ := Z.cell k α) (φ := W.cell c α) fun _ h => ⟨le h.1, h.2⟩
  · have e := Cell.area_finsetSup (s := univ) (ψ := (u · • Z.cell k α)) fun x _ y _ ne => disjoint_iff_inf_le.2 <| Cell.le_def.2 fun _ _ h =>
      (ne (Subtype.ext (((tile ..).1 h.1).1.trans ((tile ..).1 h.2).1.symm))).elim
    simpa using e.ge.trans <| Cell.area_mono (φ := W.cell c α) <| Finset.sup_le fun x _ => Cell.le_def.2 fun y a h =>
      ⟨by simpa using mul_mem (mem x).1 (le (Cell.mem_translate.1 h).1), ((tile ..).1 h).2⟩
  rw [Cell.mem_about] at m
  obtain ⟨x, i, z, e⟩ := W.exists_eq m.1
  exact Cell.mem_finsetSup.2 ⟨⟨x, x, ⟨i, z⟩, rfl⟩, mem_univ _, by
    simpa [mul_assoc, -Level.mem_cell] using (tile ⟨x, x, ⟨i, z⟩, rfl⟩ (y * g⁻¹) a).2 ⟨(QuotientGroup.mk_mul_of_mem x (Z.real _)).symm.trans (congrArg _ e), m.2⟩⟩

end

theorem nonempty_level [Datum] (V) (v : V ∈ 𝓝 (1 : LeafGroup)) : Nonempty (Level (G := 𝔾c) realFactor V) := by
  obtain ⟨N, z, l⟩ := G.exists_level_subset (G.continuous_toGc.tendsto' 1 1 (map_one _) v)
  let H := (NormOneGroup.level _ _ N).map G.toGc
  have proj {x} (m : x ∈ H) : realFactor.proj x = 1 := by obtain ⟨x, m, rfl⟩ := m; simp [G.realPart_of_level m]
  let W : Subgroup LeafGroup := {
    carrier := {u | ∃ x ∈ H, ∃ r, x * realFactor.incl r = u}
    one_mem' := ⟨1, one_mem _, 1, by simp⟩
    mul_mem' := by rintro _ _ ⟨x, a, r, rfl⟩ ⟨y, b, s, rfl⟩; exact ⟨_, mul_mem a b, r * s, by simp [mul_assoc, (realFactor.commute (proj b) r).left_comm]⟩
    inv_mem' := by rintro _ ⟨x, a, r, rfl⟩; exact ⟨_, inv_mem a, r⁻¹, by simp [(realFactor.commute (proj a) r).eq]⟩ }
  refine ⟨⟨W, W.isOpen_of_mem_nhds (g := G.toGc 1) ?_⟩, fun r => ⟨1, one_mem _, r, one_mul _⟩, ?_⟩
  · rw [← G.isOpenQuotientMap_toGc.map_nhds_eq]
    exact (G.eventually_level z).mono fun g m => ⟨_, ⟨_, m, rfl⟩, ArchimedeanGroup.toReal (G.realPart g), by rw [(realFactor.commute (proj ⟨_, m, rfl⟩) _).eq]; simp⟩
  rintro _ ⟨x, a, r, rfl⟩ e
  obtain rfl : r = 1 := by simpa [proj a] using e
  obtain ⟨x, m, rfl⟩ := a
  simpa using l m

end SteinbergForms.Canonical.Folding.Flats
