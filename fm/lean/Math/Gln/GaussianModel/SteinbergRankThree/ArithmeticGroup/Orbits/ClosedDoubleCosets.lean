import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Orbits.Mixing

namespace SteinbergRankThree.Orbits

open Filter Topology Set
open scoped MatrixGroups

theorem isClosed_exists {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {B : Set Y} {P : X → Y → Prop} (c : IsCompact B)
    (h : IsClosed {p : X × Y | P p.1 p.2}) : IsClosed {x | ∃ y ∈ B, P x y} := ⟨isOpen_iff_mem_nhds.2 fun _ n =>
  (c.eventually_forall_of_forall_eventually (P := (¬P · ·)) fun y m => h.compl_mem_nhds fun p => n ⟨y, m, p⟩).mono fun _ k ⟨y, m, p⟩ => k y m p⟩

variable [Datum] {K : OpenSubgroup SL(3, ℚ_[ℓ])} (s : Split ℝ) {C : Set G}

theorem commute_sl {g m} (h : Commute (s.slAt g) m) : Commute g (s.sl m) := by rw [commute_iff_eq, mul_sl, h.mul_inv_cancel]

variable (C) in
def Crowded (c : G) : Prop := ∀ V, IsOpen V → c ∈ V → (s.slAt '' (V ∩ C)).Infinite

theorem isClosed_crowded : IsClosed {c | Crowded s C c} :=
  isClosed_of_closure_subset fun _ h V o m => let ⟨_, m, k⟩ := mem_closure_iff.1 h V o m; k V o m

variable (closed : IsClosed C) (inv : ∀ γ ∈ Λ K, ∀ δ ∈ Λ K, ∀ c ∈ C, γ * c * δ⁻¹ ∈ C)
include inv

theorem Crowded.mul {c γ δ} (h : Crowded s C c) (p : γ ∈ Λ K) (q : δ ∈ Λ K) : Crowded s C (γ * c * δ⁻¹) := fun V o m f =>
  h ((γ * · * δ⁻¹) ⁻¹' V) (o.preimage (by fun_prop)) m <| (f.image ((s.slAt γ)⁻¹ * · * s.slAt δ)).subset <|
    image_subset_iff.2 fun c k => ⟨_, ⟨_, ⟨k.1, inv γ p δ q c k.2⟩, rfl⟩, by simp [mul_assoc]⟩

include closed

theorem Crowded.exists_many {c} (h : Crowded s C c) (n : ℕ) :
    ∃ T : Finset (ℝ × ℝ), T.card = n ∧ ∃ z y, ∀ x ∈ T, ∃ v, s.slAt v = horo x ∧ z * v * y⁻¹ ∈ C := by
  classical
  obtain ⟨U, cU, nhd⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨B, cB, red⟩ := exists_compact K
  let R (z y m) := ∃ k ∈ U ∩ {k | s.slAt k = 1}, z * (s.sl m * k) * y⁻¹ ∈ C
  have cR {X : Type} [TopologicalSpace X] {z y : X → G} {m : X → SL(3, ℝ)} (_ : Continuous z) (_ : Continuous y) (_ : Continuous m) :
      IsClosed {x | R (z x) (y x) (m x)} :=
    isClosed_exists (cU.inter_right (isClosed_eq s.continuous_slAt continuous_const))
      (closed.preimage (f := fun p : X × G => z p.1 * (s.sl (m p.1) * p.2) * (y p.1)⁻¹) (by fun_prop))
  have left {z y m γ δ} (p : γ ∈ Λ K) (q : δ ∈ Λ K) : R z y m → R (γ * z) (δ * y) m :=
    .imp fun k => .imp_right fun h => by simpa [mul_assoc] using inv γ p δ q _ h
  have right {z y m} (n) : R z y m → R (z * s.sl n) (y * s.sl n) (n⁻¹ * m * n) :=
    fun ⟨k, a, b⟩ => ⟨k, a, by simpa [mul_assoc, ← (commute_sl s (a.2.symm ▸ Commute.one_left n)).eq] using b⟩
  let M (T : Finset (ℝ × ℝ)) (z y) := Crowded s C (z * y⁻¹) ∧ ∀ x ∈ T, R z y (horo x)
  suffices ∃ T : Finset _, T.card = n ∧ ∃ z y, M T z y from
    let ⟨T, e, z, y, _, h⟩ := this; ⟨T, e, z, y, fun x m => let ⟨k, a, b⟩ := h x m; ⟨_, by simpa using a.2, b⟩⟩
  induction n with
  | zero => exact ⟨∅, rfl, c, 1, by simpa [M]⟩
  | succ n ih =>
    obtain ⟨T, rfl, z, y, h⟩ := ih
    let S := {m | ∃ z y, M T z y ∧ R z y m}
    have e : S = {m | ∃ p ∈ B ×ˢ B, M T p.1 p.2 ∧ R p.1 p.2 m} := ext fun m => ⟨fun ⟨z, y, h, r⟩ =>
      let ⟨γ, p, a⟩ := red z; let ⟨δ, q, b⟩ := red y
      ⟨(γ * z, δ * y), ⟨a, b⟩, ⟨by simpa [mul_assoc] using h.1.mul s inv p q, fun x m => left p q (h.2 x m)⟩, left p q r⟩, fun ⟨_, _, h⟩ => ⟨_, _, h⟩⟩
    suffices (horo ⁻¹' S).Infinite from
      let ⟨x, ⟨z, y, h, r⟩, new⟩ := this.exists_notMem_finset T
      ⟨insert x T, T.card_insert_of_notMem new, z, y, h.1, (Finset.forall_mem_insert ..).2 ⟨r, h.2⟩⟩
    refine infinite_horo ?_ (fun x m ⟨z, y, h, r⟩ => ⟨_, _, ⟨by simpa [mul_assoc] using h.1, fun u m => ?_⟩, right _ r⟩) ?_
    · rw [e]
      refine isClosed_exists (cB.prod cB) (.and (.and ((isClosed_crowded s).preimage (continuous_snd.fst.mul continuous_snd.snd.inv)) ?_)
        (cR continuous_snd.fst continuous_snd.snd continuous_fst))
      simp only [ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ => cR continuous_snd.fst continuous_snd.snd continuous_const
    · simpa only [(horo_comm x u).inv_mul_cancel] using right (horo x) (h.2 u m)
    · intro no
      have t := (show Continuous fun c => z⁻¹ * c * y by fun_prop).tendsto' (z * y⁻¹) 1 (by simp)
      have t' := (show Continuous fun b => (s.sl (s.slAt b))⁻¹ * b by fun_prop).tendsto' 1 1 (by simp)
      obtain ⟨V, sub, o, m⟩ := eventually_nhds_iff.1 (t.eventually (((s.continuous_slAt.tendsto' 1 1 (map_one _)).eventually no).and (t'.eventually_mem nhd)))
      refine h.1 V o m ((finite_singleton (s.slAt z * 1 * (s.slAt y)⁻¹)).subset (image_subset_iff.2 fun c k => ?_))
      have : s.slAt (z⁻¹ * c * y) = 1 := by_contra fun ne =>
        (sub c k.1).1 ⟨ne, z, y, h, _, ⟨(sub c k.1).2, by simp [mul_assoc]⟩, by simpa [mul_assoc] using k.2⟩
      rw [← this]; simp [mul_assoc]

theorem Crowded.mem {c} (h : Crowded s C c) (g) : g ∈ C := closed.closure_subset <| mem_closure_iff_nhds.2 fun W nhd => by
  obtain ⟨B, cB, red⟩ := exists_compact K
  choose O U oO mO oU mU sub using fun y => mem_nhds_prod_iff'.1 ((continuous_fst.mul continuous_snd.inv).tendsto' (g * y, y) g (by simp) nhd)
  obtain ⟨J, cover⟩ := cB.elim_finite_subcover U oU fun y _ => mem_iUnion.2 ⟨y, mU y⟩
  obtain ⟨n, spread⟩ := exists_spread K s (fun j : J => oO j) fun j => ⟨_, mO j⟩
  obtain ⟨T, card, z, y, h⟩ := h.exists_many s closed inv n
  choose! v e m using h
  obtain ⟨a, ne⟩ := spread T v card e
  have o : IsOpen {z | ∀ j : J, ∃ x ∈ T, ∃ γ ∈ Λ K, γ * (z * (v x * a)) ∈ O j} := isOpen_iff_eventually.2 fun z h => eventually_all.2 fun j =>
    let ⟨x, p, γ, q, h⟩ := h j
    (((oO j).preimage (show Continuous fun z => γ * (z * (v x * a)) by fun_prop)).eventually_mem h).mono fun _ h => ⟨x, p, γ, q, h⟩
  obtain ⟨u, γ, p, h⟩ := exists_horo K s o ne z
  obtain ⟨δ, q, k⟩ := red (y * s.sl (horo u) * a)
  obtain ⟨j, hj, k⟩ := mem_iUnion₂.1 (cover k)
  obtain ⟨x, hx, γ', p', h⟩ := h ⟨j, hj⟩
  refine ⟨_, sub j (mk_mem_prod h k), ?_⟩
  simpa [mul_assoc, ← (commute_sl s ((e x hx).symm ▸ horo_comm x u)).left_comm] using inv _ (mul_mem p' p) δ q _ (m x hx)

theorem finite_image {g} (n : g ∉ C) {B : Set G} (c : IsCompact B) : (s.slAt '' (B ∩ C)).Finite := by
  have (c : G) : ∃ V, IsOpen V ∧ c ∈ V ∧ (s.slAt '' (V ∩ C)).Finite := by
    contrapose! n; exact Crowded.mem s closed inv n g
  choose V o m f using this
  obtain ⟨J, cover⟩ := c.elim_finite_subcover V o fun y _ => mem_iUnion.2 ⟨y, m y⟩
  exact (J.finite_toSet.biUnion fun j _ => f j).subset (image_subset_iff.2 fun c h =>
    let ⟨j, p, q⟩ := mem_iUnion₂.1 (cover h.1); mem_biUnion p ⟨c, ⟨q, h.2⟩, rfl⟩)

end SteinbergRankThree.Orbits
