import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.PartialSums
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.ScalarSections

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] {ρ : σ → H → P → ℝ≥0}

theorem Cuts.Le.sign [OpensMeasurableSpace H] {L : Cuts K P H} {s} (h : L.Le s ρ) (n : ℕ) : L.Le ((-1 : ℤ) ^ n • s) ρ := by
  rcases neg_one_pow_eq_or ℤ n with e | e <;> simp [e, h, h.neg]

namespace Peaks

variable (N : Peaks P H) (L : Cuts K P H) {w : Fin N.m → ℝ}

theorem exists_depth (n : ∀ S : Finset (Fin N.m), IsNef fun i g z => ρ i g z * N.ω g z ^ ∑ c ∈ S, expo (w c) i) (pos : ∀ c, 0 < w c) {C : Set H}
    (c : IsCompact C) (ε) : ∀ᶠ 𝕜 in atTop, ∀ R, ∃ T, ∀ F, N.Full C R F → ∀ δ > 0, ∀ᶠ i in σ.𝒰, ∀ g ∈ C, ∀ f : Finset (Fin N.m) → P → Cl,
      (∀ S, f S ∈ Sec 𝕜 (region P R) fun z => ρ i g z * N.ω g z ^ ∑ c ∈ S, expo (w c) i) →
      (∀ S, ∀ z ∈ region P R, ‖Half.koszul (fun c => N.part F g (expo (w c) i) c) f S z‖₊ ≤ size T i) → ∃ y : Finset (Fin N.m) → P → Cl,
        (∀ S, y S ∈ Sec 𝕜 (region P R) fun z => size δ i * ρ i g z * N.ω g z ^ ∑ c ∈ S, expo (w c) i) ∧
        ∀ S, f S - Half.koszul (fun c => N.part F g (expo (w c) i) c) y S ∈
          Sec 𝕜 (region P R) fun z => (ℓ : ℝ≥0)⁻¹ ^ expo ε i * (size δ i * ρ i g z) * N.ω g z ^ ∑ c ∈ S, expo (w c) i := by
  filter_upwards [(n ∅).eventually, eventually_all.2 fun S => (n S).schwarz] with 𝕜 nf sc R
  obtain ⟨𝓡, nf, mem⟩ := nf R C c
  choose t sc using fun S => sc S R C c
  obtain ⟨T, hT⟩ := (eventually_all.2 fun S => eventually_lt_atBot (0 ⊓ -ε - t S)).exists
  simp only [lt_sub_iff_add_lt, lt_inf_iff] at hT
  refine ⟨T, fun F full δ d => ?_⟩
  filter_upwards [mem, eventually_all.2 sc, (tendsto_atTop.2 (const_le_size · d)).eventually (full.exact c nf), eventually_all.2 fun c => scaledExponent_pos (pos c),
    eventually_all.2 fun S => size_le_inv_pow_exponent (hT S).1 (hT S).2] with i mem sc ex pos le g m f hf small
  obtain ⟨τ, k, e⟩ := mem g m
  replace e z (m : z ∈ region P R) : ρ i g z = τ z := by simpa using e m
  obtain ⟨y, a, b⟩ := ex g m _ _ rfl (Set.eqOn_refl ..) τ k _ (fun c => (pos c).ne') (expo ε i) f (fun S => Sec_mono le_rfl (fun z r => by rw [e z r]) (hf S)) fun S =>
    ⟨N.isFn_koszul (fun S => (hf S).1) _ _ _ _, fun z r => (sc S g m 1 _ _ ⟨N.isFn_koszul (fun S => (hf S).1) _ _ _ _, fun z r =>
      (nnnorm_koszul_le (fun c => by simp [N.part_le]) (fun S => (hf S).2 z r) S).trans (mul_assoc ..).le⟩ (small S) z r).trans
        (by grw [← size_add, le, e z r, ← mul_assoc])⟩
  exact ⟨y, fun S => Sec_mono le_rfl (fun z r => by rw [e z r]) (a S), fun S => Sec_mono le_rfl (fun z r => by rw [e z r]) (b S)⟩

def scalar (w : ℝ) (c : Fin N.m) : L.End := L.scalar (N.Z c) fun a i z => N.θ c a z ^ expo w i

theorem isScalar {w} (h : 0 < w) (c) : IsScalar (N.Z c) fun a (i : σ) z => N.θ c a z ^ expo w i where
  measurable := N.measurable c
  isMult a := (N.isFn c a).isMult_pow (.expo w)
  coef := ⟨⊥, fun a => .of_forall fun _ => (N.isFn c a).pow _⟩
  small R t k := by
    obtain ⟨η, p, e⟩ := exists_pos_pow_exponent_le_size (σ := σ) h t
    exact (N.small c R k p).mono fun a s n => e.mono fun i e z m => by grw [nnnorm_pow, s n z m, e]

def partOp (F : ∀ c, Finset (N.α c)) (w : ℝ) (c : Fin N.m) : L.End := ∑ a ∈ F c, L.only (N.Z c a) * L.mul fun i z => N.θ c a z ^ expo w i

variable [OpensMeasurableSpace H]

theorem models_kos (w : Fin N.m → ℝ) (e : Finset (Fin N.m) → κ) (F S) : L.Models (fun s => kos (fun c => N.partOp L F (w c) c) (fun S => s (e S)) S)
    fun i g f => Half.koszul (fun c => N.part F g (expo (w c) i) c) (fun S => f (e S)) S := by
  classical
  refine (Cuts.Models.sum (F := S) fun c _ => (Cuts.Models.sum (F := F c) fun a _ =>
    ((Cuts.Models.var (e (S.erase c))).mul ((N.isFn c a).isMult_pow (.expo (w c)))).only (N.measurable c a)).intSmul
      ((-1) ^ (S.filter (· < c)).card)).congr (by simp [kos, partOp]) fun i g f => Finset.sum_congr rfl fun c _ => ?_
  ext z; simp [part, mul_assoc, Finset.sum_filter, Finset.sum_mul, ite_apply]

theorem koszul_near (n : IsNef ρ) (pos : ∀ c, 0 < w c) {ε} (le : ∀ c, ε ≤ w c) (R) {f : Finset (Fin N.m) → L.Fun}
    (l : ∀ S, L.Le (f S) fun i g z => ρ i g z * N.ω g z ^ ∑ c ∈ S, expo (w c) i) (e : kos (fun c => N.scalar L (w c) c) f = 0) :
    ∃ x : Finset (Fin N.m) → L.Fun, (∀ S, L.Le (x S) fun i g z => ρ i g z * N.ω g z ^ ∑ c ∈ S, expo (w c) i) ∧ ∀ S,
      L.Le (f S - kos (fun c => N.scalar L (w c) c) x S) fun i g z => lowerOnPatch .univ R 1 g z ^ expo ε i * (ρ i g z * N.ω g z ^ ∑ c ∈ S, expo (w c) i) := by
  classical
  replace n (S : Finset (Fin N.m)) := n.mul (N.isNef.power ((IsCount.expo _).mono ((scaledExponent_sum (S := S) fun c _ => (pos c).le).mono fun _ => Eq.ge)))
  have wd S := ((isWeight_dip_univ_one R).power (.expo ε)).mul (n S).1
  have deep : ∀ᶠ i : σ in σ.𝒰, ∀ c, (ℓ : ℝ≥0)⁻¹ ^ expo (w c) i ≤ (ℓ : ℝ≥0)⁻¹ ^ expo ε i :=
    eventually_all.2 fun c => (scaledExponent_mono (le c)).mono fun _ => pow_le_pow_of_le_one zero_le ell_inv_le_one
  obtain ⟨F, full⟩ := (N.eventually_full L.bounded R).exists
  have lim S : Tendsto (fun F => kos (fun c => N.partOp L F (w c) c) f S) atTop (𝓝 0) := by
    rw [← show _ = (0 : L.Fun) from congrFun e S]; simp only [kos, partOp, LinearMap.sum_apply]
    exact tendsto_finsetSum _ fun c _ => (Tendsto.comp ((N.isScalar (pos c) c).hasSum _) (N.tendsto_colour c)).zsmul _
  obtain ⟨x, b, eq⟩ := Cuts.transfer (τ := Sum.elim _ _) (fun S => .var S) (fun S => (N.models_kos L w Sum.inl F S).add (.var (.inr S)))
    (fun S => (n S).1) (Sum.forall.2 ⟨fun S => (n S).1, wd⟩) l <| by
    filter_upwards [N.exists_depth n pos L.bounded ε] with 𝕜 h
    choose T h using h
    choose G sub fl small using fun R => ((eventually_ge_atTop F).and ((N.eventually_full L.bounded R).and
      (eventually_all.2 fun S => Jets.tendsto_zero.1 (lim S) (R + 1) (T R)))).exists
    filter_upwards [L.shadow_obeys 𝕜 f _, eventually_countable_forall.2 fun R => eventually_all.2 fun S =>
      (N.models_kos L w id (G R) S).bdd (𝕜 := 𝕜) (s := f) (small R S) (.of_forall fun _ _ _ k => N.isFn_koszul k _ _ _ _)] with x ob small _ R' t δ d
    filter_upwards [eventually_all.2 (small R'), h R' _ (fl R') δ d, eventually_all.2 (ob.2.2 · R'), deep] with i small h hf deep
    have m := subset_closure (ob.1 i)
    obtain ⟨y, a, b⟩ := h _ m _ hf small
    refine ⟨Sum.elim y fun S => x.f i S - Half.koszul (fun c => N.part F (x.g i) (expo (w c) i) c) y S, Sum.forall.2 ⟨by simpa [mul_assoc] using a,
      fun S => ⟨(hf S).1.sub (N.isFn_koszul (fun S => (a S).1) _ _ _ _), fun z r => ?_⟩⟩, by simp⟩
    simp only [Sum.elim_inr, lowerOnPatch, Pi.sub_apply]; split_ifs with k
    · have := nnnorm_add_le_of ((b S).2 z r) (nnnorm_koszul_le (q := (fun c => N.part (G R') (x.g i) (expo (w c) i) c) - fun c => N.part F (x.g i) (expo (w c) i) c)
        (fun c => (full.sub_le (sub R') m k.2 ..).trans (mul_le_mul_left (deep c) _)) (fun S => (a S).2 z r) S)
      simp only [Koszul.sub_koszul, Pi.sub_apply, sub_add_sub_cancel] at this
      exact this.trans_eq (by ring)
    · simp only [Pi.one_apply, one_pow, one_mul]
      exact nnnorm_sub_le_of (le_mul_of_one_le_of_le (one_le_size.2 d.le) ((hf S).2 z r))
        ((nnnorm_koszul_le (c := 1) (fun c => by simp [N.part_le]) (fun S => (a S).2 z r) S).trans_eq (by ring))
  refine ⟨fun S => x (.inl S), fun S => b _, fun S => ?_⟩
  rw [← eq S, add_sub_right_comm, ← neg_sub]; simp only [kos, ← Finset.sum_sub_distrib, ← smul_sub, partOp, LinearMap.sum_apply]
  refine (Cuts.Le.sum fun c m => Cuts.Le.sign ?_ _).neg.add (b (.inr S))
  refine (N.isScalar (pos c) c).le_tail (F c) (n _).1 (wd S) (fun a k _ => deep.mono fun i deep g u z _ => ?_) (b (.inl (S.erase c)))
  suffices ‖N.θ c a z ^ expo (w c) i‖₊ ≤ lowerOnPatch .univ R 1 g z ^ expo ε i * N.ω g z ^ expo (w c) i by
    grw [this, ← Finset.add_sum_erase S _ m]; exact le_of_eq (by ring)
  rw [nnnorm_pow, lowerOnPatch]; split_ifs with r
  · grw [full c a k g (subset_closure u.2) u.1 z r.2, mul_pow, deep c]
  · grw [N.le u.1]; simp

end Peaks

end SteinbergRankThree.Lam
