import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.ReductionToOrdinary
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.IntrinsicFlip

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L}

theorem excess_preimage_endomorphism (f : Ω.Map Unit Unit) (X Y) : exc X (f.preimage Y) = exc (f.image X) Y := by
  have a := f.rk_exact (X ⊓ f.preimage Y)
  rw [f.image_inf_preimage, inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le)] at a
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact X]

theorem excess_finsetInf_finsetInf_le_sum {α : Type} (s : Finset α) (X Y : α → Ω.Sub Unit) : exc (s.inf X) (s.inf Y) ≤ ∑ a ∈ s, exc (X a) (Y a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => grw [Finset.inf_cons, Finset.inf_cons, Finset.sum_cons, excess_inf_inf, ih]

section
variable {f g h p q Φ Ψ V V' : Ω.Map Unit Unit} {X : Ω.Sub Unit} {x : Unit → Ω.M}

theorem apply_of_mul (e : f * g = h) (x) : f (g x) = h x := congrArg (· x) e

def flipped (p Φ Ψ V : Ω.Map Unit Unit) := p * Ψ * V * (Φ * p) + (1 - p)

theorem flipped_mul (idem : p * p = p) (e : q * (Φ * p) = Φ * p ∧ Ψ * (Φ * p) = p ∧ Φ * p * Ψ * q = q) (a : q * V' = V') (b : V * V' = q) :
    flipped p Φ Ψ V * flipped p Φ Ψ V' = 1 := Lin.Map.ext fun x => by
  have := apply_of_mul (show Ψ * (V * (Φ * p * Ψ * V') * (Φ * p)) = p by rw [← a, ← mul_assoc (Φ * p * Ψ), e.2.2, a, b, e.1, e.2.1]) x
  simp only [Lin.Map.mul_apply] at this; simp [flipped, apply_of_mul idem, this]

theorem flipped_mem (idem : p * p = p) (a : ∀ x ∈ X, (p * Ψ) x ∈ X) (m : (V * (Φ * p)) x ∈ X) : flipped p Φ Ψ V x ∈ p.ker ⊔ X :=
  sup_comm X _ ▸ Lin.Sub.mem_sup.2 ⟨_, a _ m, (1 - p) x, by simp [apply_of_mul idem], rfl⟩

theorem flipped_keeps (a : ∀ {x}, x ∈ X → p x ∈ X) (b : ∀ {x}, x ∈ X → Φ x ∈ X) (c : ∀ {x}, x ∈ X → Ψ x ∈ X) (d : ∀ {x}, x ∈ X → V x ∈ X) (m : x ∈ X) :
    flipped p Φ Ψ V x ∈ X := add_mem (a (c (d (b (a m))))) (sub_mem m (a m))

theorem excess_range_inf_le_of_factor {N Y Y' : Ω.Sub Unit} (e : q * (f * p) = f * p) (n : ∀ x ∈ N, f x ∈ N) (l : ∀ x, (f * p) x ∈ Y' → p x ∈ Y) :
    exc (p.range ⊓ N) Y ≤ exc (q.range ⊓ N) Y' := by
  refine le_trans ?_ ((excess_preimage_endomorphism f (p.range ⊓ N) Y').trans_le (excess_mono₃ (image_le_iff.2 fun x m => ?_) le_rfl))
  · rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; refine sub_le_sub_left (rk_mono (le_inf inf_le_left fun x m => ?_)) _
    obtain ⟨y, -, rfl⟩ := mem_image.1 m.1.1; exact l y (mem_preimage.1 m.2 :)
  · obtain ⟨y, -, rfl⟩ := mem_image.1 m.1; exact mem_preimage.2 ⟨mem_image.2 ⟨_, trivial, apply_of_mul e y⟩, n _ m.2⟩

end

theorem Huge.jet_closed (H : Huge Ω W) {Q : H.J → Width τ} (F : ∀ j, Frame W (Q j)) [∀ j, (Q j).Linear] {A B C a x c} (z : 0 ≤ x) (l : x < c)
    (h : ∀ y, x < y → y ≤ c → A * H.jet F a y * B = C) : A * H.jet F a x * B = C := by
  refine Lin.Map.graph_injective (eq_of_forall_dist_le fun ε p => ?_)
  obtain ⟨y, lt, le⟩ := exists_between (lt_min l (lt_add_of_pos_right x (half_pos p)))
  have e (v) : H.jet F a x (H.jet F a y v) = H.jet F a x v := apply_of_mul (by rw [H.jet_mul_jet, min_eq_left lt.le]) v
  have a₁ : (H.jet F a y - H.jet F a x).range = (1 - H.jet F a x).image (H.jet F a y).range := by ext; simp [e]
  have a₂ : (H.jet F a x).range ≤ (H.jet F a y).range ⊓ (1 - H.jet F a x).ker := image_le_iff.2 fun v _ => mem_preimage.2
    ⟨mem_image.2 ⟨_, trivial, apply_of_mul (H.jet_mul_of_le F lt.le) v⟩, mem_preimage.2 (by simp [apply_of_mul (H.jet_mul_of_le F le_rfl)])⟩
  rw [lt_min_iff] at le
  grw [← h y lt le.1.le, dist_comm, Lin.Map.dist_graph, rk_mul_sub, rk_mul_sub, a₁, Lin.Map.rk_image (1 - _), excess_eq_rank_sub_rank_inf₂, ← a₂, H.rk_jet F z, H.rk_jet F (z.trans lt.le)]
  simp; grind

namespace Setting.Rig
variable {S : Setting Ω W} (G : S.Rig)

theorem exists_flip_jets : ∃ Φ Ψ : Ω.Map Unit Unit, (∀ U ∈ [Φ, Ψ], (On (S.P.sites ∪ G.sites ∪ S.lines)).HasMap U ∧ ∀ p, U ∈ S.intrinsic p G.all) ∧
    (∀ a, ∀ v ∈ Set.Icc 0 (1 / 2), S.jetQ a v * (Φ * S.jetP a v) = Φ * S.jetP a v ∧ Ψ * (Φ * S.jetP a v) = S.jetP a v ∧ Φ * S.jetP a v * Ψ * S.jetQ a v = S.jetQ a v) ∧
    ∀ a, S.jetQ a S.ε * Φ * S.jetP 0 (5 / 8) = Φ * S.jetP a S.ε * S.jetP 0 (5 / 8) := by
  obtain ⟨Φ, Ψ, m, inv, deg, zero⟩ := G.exists_flip
  have A (a) (v) (h : v ∈ Set.Icc 0 (1 / 2)) : S.jetQ a v * (Φ * S.jetP a v) = Φ * S.jetP a v := by
    have := S.jet_closed S.Q (A := 1) (B := Φ * S.jetP 0 v) (c := 3 / 4) h.1 (by linarith [h.2]) (deg v · h.1)
    rw [← show S.jetP 0 v * _ = S.jetP a v from S.jet_mul_of_le _ le_rfl, ← mul_assoc Φ, ← this]; simp only [one_mul, ← mul_assoc, S.jet_mul_of_le S.Q le_rfl]
  refine ⟨Φ, Ψ, m, fun a v h => ?_, fun a => ?_⟩
  · have B : Ψ * (Φ * S.jetP a v) = S.jetP a v := by
      simpa only [mul_assoc, S.jet_mul_of_le _ (show v ≤ 5 / 8 by linarith [h.2])] using congrArg (· * S.jetP a v) inv
    have : (Φ * S.jetP a v).range = (S.jetQ a v).range := eq_of_le_of_rk_le (A a v h ▸ (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top)) <| by
      grw [← Ψ.rk_image_le (Φ * _).range, ← Lin.Map.image_comp, ← Lin.Map.mul_eq_comp, B, S.rk_jet _ h.1, S.rk_jet _ h.1]
    refine ⟨A a v h, B, Lin.Map.ext fun x => ?_⟩
    obtain ⟨y, -, e⟩ := mem_image.1 (this.ge (mem_image.2 ⟨x, trivial, rfl⟩))
    rw [Lin.Map.mul_apply, ← e, ← Lin.Map.mul_apply, mul_assoc, B, mul_assoc, S.jet_mul_of_le _ le_rfl]
  · have l : S.ε < 5 / 8 := by linarith [S.ε_le]
    have := S.jet_closed (fun _ => S.P) (a := a) (A := S.jetQ a S.ε * Φ * S.jetP 0 (5 / 8)) (B := S.jetP 0 (5 / 8)) (C := S.jetQ a S.ε * Φ * S.jetP 0 (5 / 8)) S.ε_pos.le l
      fun y h k => .symm (by simpa [sub_mul, mul_sub, mul_assoc, S.jet_mul_of_le _ le_rfl, sub_eq_zero] using zero a y h k)
    rw [← this, mul_assoc (_ * Φ), S.jet_mul_of_le _ l.le, mul_assoc _ Φ, A a _ ⟨S.ε_pos.le, S.ε_le⟩]

theorem jet_mem {p : RayPrime} {a : Fld} (h : a ∈ integralSubring₃ p) : S.jetP a S.ε ∈ S.intrinsic p G.all :=
  have P := S.gives_jet (fun _ => S.P) a S.ε
  S.mem_intrinsic_of_off p _ (fun _ => S.const_mem p _ (.of S.P) (S.plainP.le.trans Set.subset_union_left) ⟨admissible_centre S.linear.short Digits.cut, fun _ => .centre .cut h⟩)
    (fun j => On.mono (Matrices.on_act _ _ (P.1 j)) (show S.P.sites ⊆ _ by sites [S.disjoint.1])) P.2

include G in
theorem nonempty_derivatives : Nonempty S.Derivatives := by
  obtain ⟨Φ, Ψ, m, flip, jets⟩ := G.exists_flip_jets
  obtain ⟨⟨oΦ, mΦ⟩, oΨ, mΨ⟩ := And.intro (m Φ (by simp)) (m Ψ (by simp))
  obtain ⟨_, _, _, _⟩ := S.disjoint; have := G.apart
  have ζ := Variable.zeta (S := S)
  let U (a b c) := flipped (S.jetP a S.ε) Φ Ψ (G.change a b c)
  have idem (a) : S.jetP a S.ε * S.jetP a S.ε = S.jetP a S.ε := S.jet_mul_of_le _ le_rfl
  have inv (a b c) : U a b c * U a c b = 1 :=
    flipped_mul (idem a) (flip a S.ε ⟨S.ε_pos.le, S.ε_le⟩) (by simp only [change, ← mul_assoc, G.jet_shift _ S.ε_mem ζ]) G.change_change
  have oA (a) : (On (S.P.sites ∪ G.sites ∪ S.lines)).HasMap (S.jetP a S.ε) := On.mono (S.on_jetP ..) (by sites)
  have keep {X : Ω.Sub Unit} (o : On (S.C.sites ∪ S.sources) X) {f} (h : (On (S.P.sites ∪ G.sites ∪ S.lines)).HasMap f) {x} := mem_of_on (X := X) (x := x) h (by sites)
  have fixes (a) {X : Ω.Sub Unit} (h : ∀ x ∈ X, U a a 0 x ∈ X) : (U a a 0).image X = X := eq_of_le_of_rk_le (image_le_iff.2 fun x m => mem_preimage.2 (h x m))
    (Lin.Map.rk_image_eq _ _ (Lin.Map.isUnit_iff.1 ⟨⟨_, _, inv a a 0, inv ..⟩, rfl⟩).1).ge
  refine ⟨G.all, ((S.P.finite.union S.C.finite).union S.Z.finite).countable.union G.countable, by unfold all; sites, fun a => ⟨U a a 0, U a 0 a, inv .., inv ..⟩,
    fun a => ?_, fun {p a} n => ?_, fun a => fixes a fun x m => ?_, fun a s z => fixes a fun x m => ?_, fun s N K v w oN oK z l le => ?_⟩
  · have o {f : Ω.Map Unit Unit} (h : (On (S.P.sites ∪ G.sites ∪ S.lines)).HasMap f) : (On (G.all ∪ S.lines)).HasMap f := On.mono h (by unfold all; sites)
    have sh {b ξ} (h : S.Variable ξ) : (On (G.all ∪ S.lines)).HasMap (G.shift S.plainC b a S.ε ξ) := On.mono (G.on_shift _ S.ε_mem b a h) (by grw [S.plainC.le])
    exact ((((o (oA a)).comp (o oΨ)).comp (((sh ζ).comp (sh (variable_fermat ..))).comp (sh ζ.neg))).comp ((o oΦ).comp (o (oA a)))).add (.sub .one (o (oA a)))
  · rw [← mem_integers_iff_abv_le_one] at n
    have k {b c} (hb : b ∈ integralSubring₃ p) (hc : c ∈ integralSubring₃ p) : U a b c ∈ S.intrinsic p G.all := have j := G.jet_mem n
      add_mem (mul_mem (mul_mem (mul_mem j (mΨ p)) (G.change_mem n hb hc)) (mul_mem (mΦ p) j)) (sub_mem (one_mem _) j)
    exact ⟨k n (zero_mem _), k (zero_mem _) n⟩
  · have : S.jetP a S.ε x = 0 := mem_preimage.1 ((S.lim_kernel (fun _ => S.P) S.ε_pos.le (by linarith [S.ε_le])).le m)
    simpa [U, flipped, this] using m
  · rw [Huge.old, S.lim_polys (fun _ => S.C) z] at m ⊢
    have o := ((S.gives_jet (fun _ => S.C) 0 s).on (S := S.C.sites ∪ S.sources) fun _ => Set.subset_union_left).image (Class.top _)
    have mul {X : Ω.Sub Unit} {f g : Ω.Map Unit Unit} (a : ∀ {x}, x ∈ X → f x ∈ X) (b : ∀ {x}, x ∈ X → g x ∈ X) {x} (m : x ∈ X) : (f * g) x ∈ X := a (b m)
    exact flipped_keeps (keep o (oA a)) (keep o oΦ) (keep o oΨ)
      (mul (mul (G.shift_mem_range a a ζ) (G.shift_mem_range 0 a (variable_fermat a 0))) (G.shift_mem_range 0 a ζ.neg)) m
  let Z := G.shift S.plainC 0 0 (3 / 4) fun j => -S.zeta j
  let K' (a) := (S.ev a).preimage ((G.shift S.plainC a a S.ε S.zeta).preimage (K a))
  have hv : v ≤ 1 / 2 := by linarith [S.M.ratio_nonneg S.ratio_c]
  obtain ⟨deg, rem⟩ := G.jet_shift_zero z l (by linarith)
  rw [Huge.old, S.lim_polys (fun _ => S.P) z, S.lim_polys S.Q (by linarith [S.M.ratio_nonneg S.ratio_c])]
  trans exc ((S.jetQ 0 w).range ⊓ N) (s.inf K')
  · have low := (flip 0 v ⟨z, hv⟩).1
    refine excess_range_inf_le_of_factor (f := Z * Φ) (by simpa only [mul_assoc, low] using congrArg (· * (Φ * S.jetP 0 v)) deg) (fun x m => ?_)
      fun x m => Lin.Sub.mem_finsetInf.2 fun a n => mem_preimage.2 ?_
    · rw [Lin.Map.mul_apply]
      exact mem_of_on (A := S.C.sites ∪ G.sites ∪ S.lines) (X := N) (G.on_shift S.plainC (by norm_num) 0 0 ζ.neg) (by sites) (keep (by sites) oΦ m)
    have e : G.change a a 0 * (Φ * S.jetP a S.ε) * S.jetP 0 v = G.shift S.plainC a a S.ε S.zeta * (S.ev a * (Z * Φ * S.jetP 0 v)) := by
      have := congrArg (· * S.jetP 0 v) (jets a)
      simp only [mul_assoc, S.jet_mul_of_le _ (show v ≤ 5 / 8 by linarith)] at this
      have r := congrArg (· * (Φ * S.jetP 0 v)) (rem a)
      simp only [mul_assoc, low] at r
      simp only [change, mul_assoc, ← this, G.ev_eq]
      rw [← mul_assoc _ (S.jetQ a S.ε), G.shift_jet _ S.ε_mem ζ.neg, ← r, ← mul_assoc _ (S.jetQ a S.ε), G.shift_jet _ S.ε_mem (variable_fermat a 0)]
    rw [step, Huge.old, S.lim_kernel (fun _ => S.P) S.ε_pos.le (by linarith [S.ε_le])]
    refine flipped_mem (idem a) (fun _ => keep (oK a n) ((oA a).comp oΨ)) ?_
    rw [apply_of_mul e, Lin.Map.mul_apply, Lin.Map.mul_apply, ← mem_preimage, ← mem_preimage]; exact Lin.Sub.mem_finsetInf.1 m a n
  grw [excess_triangle₄ _ (s.inf fun a => (S.ev a).preimage (K a)), excess_finsetInf_finsetInf_le_sum, Finset.mul_sum]; gcongr with a n
  grw [Lin.Map.excess_preimage_le₄, excess_preimage_endomorphism, G.excess_shift_image_le a (oK a n)]

end Setting.Rig

instance : HasDerivatives := ⟨fun S => S.nonempty_rig.elim Setting.Rig.nonempty_derivatives⟩

end RankTwoForms.Integers.Frobenius
