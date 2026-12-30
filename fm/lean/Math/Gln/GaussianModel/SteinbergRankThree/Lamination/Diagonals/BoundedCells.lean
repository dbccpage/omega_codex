import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.CellProducts
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Nets

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Function Filter Topology
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} {𝕜 : Coef}

theorem under_taylorAlong {m n : σ → ℕ} {f : σ → (ι → Hs) → Cl} {c W : ℕ} (o : ∀ i, IsFn 𝕜 (f i)) (h : ∀ R, Under n f R ↑(c + W * R))
    (l : ∀ᶠ i in σ.𝒰, m i ≤ W * n i) (a b) (γ : GL (Fin 3) ℚ_[ℓ]) :
    ∃ c : ℤ, ∀ R, Under n (fun i => taylorAlong (m i) b (fun z : ι → Hs => γ • z a) (f i)) R (c + 6 * W * R) := by
  obtain ⟨y, p⟩ := exists_vertex
  obtain ⟨e, q⟩ := exists_region (γ • y)
  refine ⟨c + W * (3 * e + 1), fun R => ?_⟩
  let R' := (0 + R) * 2 + e
  refine .mono (c := ↑(c + W * R' + (R' + 1 + R') * W)) ?_ (by simp only [R']; push_cast; linarith)
  filter_upwards [h R', l] with i h l z r
  have u : γ • z a ∈ region Hs R' := smul_mem_region_add p (mem_region_pi.1 r a) q
  have v : z ∈ region _ R' := region_mono (by omega) r
  clear_value R'
  have k (x y : Cl) : ‖x - y‖₊ ≤ ‖x‖₊ ⊔ ‖y‖₊ := by simpa [sub_eq_add_neg] using IsUltrametricDist.nnnorm_add_le_max x (-y)
  have d : ‖coord (z b) - coord (γ • z a)‖₊ ≤ ℓ ^ R' := pi_nnnorm_le_iff.2 fun j => (k _ _).trans (max_le ((mem_region_pi.1 v b).1 j) (u.1 j))
  have s := sub_taylorAlong_le (a := b) (φ := fun z : ι → Hs => γ • z a) ⟨o i, h⟩ u v (m i)
  grw [d] at s
  rw [← sub_sub_cancel (f i z) (taylorAlong ..)]
  refine (k _ _).trans (max_le ((h z v).trans ?_) (s.trans ?_)) <;> simp only [zpow_natCast, ← pow_add, ← pow_mul] <;>
    exact pow_le_pow_right₀ one_lt_ell.le (by nlinarith [Nat.zero_le ((R' + 1 + R') * W * n i), Nat.mul_le_mul_left (R' + 1 + R') l])

theorem isNull_of_slices {f : σ → (ι → Hs) → Cl} (a : ι)
    (h : ∀ R (z : σ → ι → Hs), (∀ᶠ i in σ.𝒰, z i ∈ region _ R) → IsNull fun i y => f i (update (z i) a y)) : IsNull f := fun R t => by
  have := exists_vertex.nonempty
  by_contra n
  simp only [← Ultrafilter.eventually_not, not_forall, exists_prop] at n
  obtain ⟨z, n⟩ := n.choice
  obtain ⟨i, l, m, n⟩ := ((h R z (n.mono fun _ => And.left) R t).and n).exists
  exact n (by simpa using l _ (mem_region_pi.1 m a))

namespace Cuts

variable {L : Cuts K (ι → Hs) (ι → G)}

theorem graph_mul_point (n : a ≠ b) (γ : GL (Fin 3) ℚ_[ℓ]) (y c t) : L.along a (fun _ => y) c * L.along b (fun z => γ • z a) t =
    L.along a (fun _ => y) c * L.along b (fun z => γ • z a) t * L.along a (fun _ => y) c := by
  obtain ⟨𝕜, u, -, v⟩ := exists_graphs γ y n
  have k := (Realises.along (L := L) u c).mul (.along v t)
  refine k.eq (k.mul (.along u c)) (.of_forall fun i f => ?_)
  simp only [← map_sub]; exact u.tay_tay_eq_zero n v (Ideal.mem_sup_left (u.sub_tay_mem ..))

theorem pointJets_graphJets {V y c s} (n : a ≠ b) (m : MeasurableSet V) (e : L.pointJets a V y c s = 0) {Z} (z : MeasurableSet Z) (δ t) :
    L.pointJets a V y c (L.graphJets a b Z δ t s) = 0 := by
  have r (Z) : Commute (L.only Z) (L.along a (fun _ => y) c) := commute_only_app Z (isOper_point a y c)
  have p (Z) : Commute (L.only Z) (L.along b (fun z => unitMat δ • z a) t) := commute_only_app Z (isOper_graph a b _ t)
  have m := measurable_pi_apply (X := fun _ => G) a m
  have o : Commute (L.only (eval a ⁻¹' V)) (L.only Z) := (only_inter m z).symm.trans (Set.inter_comm .. ▸ only_inter z m)
  have : L.pointJets a V y c * L.graphJets a b Z δ t =
      L.only Z * (L.along a (fun _ => y) c * L.along b (fun z => unitMat δ • z a) t) * L.pointJets a V y c := by
    rw [pointJets, graphJets, mul_assoc, ← (r Z).left_comm, ← (o.mul_right ((r _).mul_right (p _))).left_comm, mul_assoc (L.only Z), ← graph_mul_point n]
  rw [← Module.End.mul_apply, this, Module.End.mul_apply, e, LinearMap.map_zero]

variable (K ι) in
theorem exists_cells_graph {U : Set Gt} (o : IsOpen U) (n : U.Nonempty) (k : IsCompact (closure U)) (W : ℕ) : ∃ S : Finset Hs,
    ∀ t > 0, ∀ (L : Cuts K (ι → Hs) (ι → G)) (s : L.Fun) ρ (c : ℕ), IsWeight ρ → L.Le s ρ →
      (∀ R, ∀ᶠ i in σ.𝒰, ∀ g, ∀ z ∈ region _ R, ρ i g z ≤ ((ℓ : ℝ≥0) ^ (c + W * R)) ^ expo t i) → ∀ a b (k : Gt) Z δ, ∀ r ≤ W * t, MeasurableSet Z →
        (∀ ε, ∀ y ∈ S, L.pointJets a {g | k * onLeaf (toGt ε) g ∈ U} (unitMat ε • y) t (L.graphJets a b Z δ r s) = 0) → L.graphJets a b Z δ r s = 0 := by
  obtain ⟨S, net⟩ := exists_net (σ := σ) o n k (6 * W)
  refine ⟨S, fun t p L s ρ c w l h a b k Z δ r q m e => ?_⟩
  have M := ((Models.var (L := L) ()).app (isOper_graph a b (unitMat δ) r)).only m
  have O (ε) : IsOpen (eval a ⁻¹' {g | k * onLeaf (toGt ε) g ∈ U} : Set (ι → G)) := o.preimage (f := fun g : ι → G => k * onLeaf _ (g a)) (by fun_prop)
  refine M.eq_zero (s := fun _ => s) (fun _ => w) (fun _ => l) ((S.eventually_all.2 fun y _ => Coef.eventually_has y).mono fun 𝕜 has => ?_)
  have lin := isLinear_taylorAlong (a := b) (show IsFn 𝕜 fun z : ι → Hs => unitMat δ • z a by is_fn)
  have N (ε y) (m : y ∈ S) := ((M.app (isOper_point a (unitMat ε • y) t)).only (O ε).measurableSet).null_over (𝕜 := 𝕜) (s := fun _ => s) (ρ := fun _ => ρ)
    (e ε y m) (.of_forall fun i g f o => by
      have := isLinear_taylorAlong (a := a) (isFn_point (P := ι → Hs) ((Hs.isFn_smul isFn_id (unitMat ε)).has (has y m))) (expo t i)
      split_ifs; exacts [this.isFn ((lin _).isFn (o _)), this.isFn isFn_zero, isFn_zero])
  filter_upwards [shadow_obeys .., eventually_countable_forall.2 fun ε => S.eventually_all.2 (N ε)] with x ⟨x₁, x₂, x₃⟩ N
  obtain z | z := (σ.𝒰.em (x.g · ∈ Z)).symm
  · exact IsNull.zero.congr (z.mono fun i n => by simp [n, Pi.zero_def])
  obtain ⟨g, -, lim⟩ := L.bounded.ultrafilter_le_nhds' (σ.𝒰.map x.g) (Ultrafilter.mem_map.2 (univ_mem' fun i => Set.mem_preimage.2 (subset_closure (x₁ i))))
  obtain ⟨d, u⟩ := under_taylorAlong (m := expo r) (n := expo t) (c := c) (W := W) (x₂ · ()) (fun R => by
    filter_upwards [h R, x₃ () R] with i h k z m using (k.2 z m).trans ((h _ z m).trans_eq (by rw [zpow_natCast])))
    (by filter_upwards [scaledExponent_mono q, eventually_exponent_nat_mul W t] with i using LE.le.trans_eq) a b (unitMat δ)
  refine .congr (f := fun i => taylorAlong (expo r i) b (fun z : ι → Hs => unitMat δ • z a) (x.f i ())) ?_ (z.mono fun i m => by simp [m])
  have mem {R R' z y} (m : z ∈ region (ι → Hs) R) (n : y ∈ region Hs R') : update z a y ∈ region _ (R + R') := mem_region_pi.2
    ((forall_update_iff z fun _ y => y ∈ region Hs _).2 ⟨region_mono le_add_self n, fun c _ => region_mono le_self_add (mem_region_pi.1 m c)⟩)
  refine isNull_of_slices a fun R y v => net t p (k * (G.toGt (g a))⁻¹) _ (d + 6 * W * R)
    (.of_forall fun i => (IsGraph.eventually_slice ⟨_, mem_Fn.2 ((lin _).isFn (x₂ i ()))⟩ _ a).exists) (fun R' => ?_) fun ε m y' s R' c => ?_
  · refine .mono (c := d + 6 * W * ↑(R + R')) ?_ (by push_cast; linarith)
    filter_upwards [v, u (R + R')] with i v u z m using u _ (mem v m)
  filter_upwards [v, z, N ε y' s (R + R') c, Tendsto.eventually_mem (f := x.g) lim ((O ε).mem_nhds (by simpa [onLeaf, mul_assoc] using m))]
    with i v z N o y' m
  have N := N _ (mem v m)
  rw [ite_eq_left o, ite_eq_left z, taylorAlong] at N
  simpa only [update_idem, update_self] using N

end Cuts

end SteinbergRankThree.Lam
