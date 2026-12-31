import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.FlatGraphs.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.OpenLattices
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.BrianconSkoda

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Forests MeasureTheory Function Set Filter MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Δ H κ : Type} [Leaf P] [Group Δ] [MulAction Δ P]
  [TopologicalSpace H] [MeasureSpace H] [MulAction Δ H] [IsLamination P Δ H] [Fintype κ] {p : Polarisation P Δ} {j k : Cocycle σ P Δ}
  {ρ A : σ → H → P → ℝ≥0} {B : κ → σ → H → P → ℝ≥0} {X : κ → Set (H × P)} {δ : H → P → ℝ} {ψ : Gt → ℝ} {a b : Map P Δ H Hs Γ G}

theorem _root_.SteinbergRankThree.Lam.Forests.Splits.lat_le (h : Forests.Splits A B) (L : Label K P Δ H) (w : IsGood p j ρ) (a : IsNef A) (b : ∀ n, IsNef (B n))
    (c : k.Keeps A) (d : ∀ n, k.Keeps (B n)) (l : ∀ n, ∀ᶠ i in σ.𝒰, B n i ≤ A i) :
    L.lat (j * k) (ρ * A) ≤ ⨆ n, L.lat (j * k) (ρ * B n) := by
  lamination_instances P Δ H
  rintro s ⟨m, t, o, u⟩
  obtain ⟨τ, w, kp, cl⟩ := w (-t / 3) (by linarith)
  have key := L.solve (.pi fun _ : Unit => ∑ b : κ, .proj b) (M := .pi .univ fun _ => L.sections (j * k)) (ρ := fun _ => τ * A) (τ := (τ * B ·))
    (fun _ => w.mul_right a) (fun n => w.mul_right (b n)) (fun _ => kp.mul c) (fun n => kp.mul (d n))
    (continuous_pi fun _ => by simp; fun_prop) (fun s m a => m a trivial) (fun x m _ _ => by simpa using sum_mem fun b _ => m b)
    (fun μ _ x u _ => by
      simp only [LinearMap.pi_apply, LinearMap.sum_apply]
      exact Cuts.Le.sum fun b _ => (u b).mono fun R => (l b).mono fun i l g a z r => by dsimp; grw [l g z]) <| by
    filter_upwards [w.shade (Γ := Δ) p.ample] with ε tw μ sh _ s _ u
    replace tw := (tw μ sh).1
    obtain ⟨x, a, e⟩ := (h.mul tw).exists_sum (L := L) (s := s ()) (tw.mul a).1 (fun n => (tw.mul (b n)).1)
      ((u ()).trans fun _ _ _ => (mul_right_comm ..).le)
    exact ⟨x, fun n => (a n).trans fun _ _ _ => (mul_right_comm ..).le, fun _ => by simp [← e, Cuts.Le.zero]⟩
  obtain ⟨x, a, e⟩ := key (fun _ => op (dilate K (-(2 * t / 3))) • s) (fun _ _ => Submodule.smul_mem _ _ m) fun _ =>
    (Cuts.le_dilate.2 u).mono fun _ => Eventually.mono cl fun i cl g _ z _ => by
      dsimp; grw [(cl g z).1]; simp only [← mul_assoc, ← size_add]; ring_nf; simp
  replace e : ∑ b, x b = op (dilate K (-(2 * t / 3))) • s := by simpa using congrFun e ()
  rw [show s = op (dilate K (2 * t / 3)) • ∑ b, x b by rw [e, smul_smul, ← op_mul, ← dilate_add]; simp, Finset.smul_sum]
  refine Submodule.sum_mem_iSup fun n => ⟨Submodule.smul_mem _ _ (a n).1, t / 3, by linarith,
    (Cuts.le_dilate.2 (a n).2).mono fun _ => Eventually.mono cl fun i cl g _ z _ => ?_⟩
  dsimp; grw [(cl g z).2]; simp only [← mul_assoc, ← size_add]; gcongr; linarith

theorem Line.same_nsmul (ν : Line P Δ H) (n : ℕ) : ((n • ν).cocycle (σ := σ) 1).Same (ν.cocycle n) := fun _ =>
  (eventually_exponent_nat_mul n 1).mono fun i e => by rw [mul_one] at e; ext; simp [e, pow_mul]

theorem Line.weight_nsmul (ν : Line P Δ H) (n : ℕ) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, (n • ν).weight 1 i g z = ν.weight n i g z :=
  (eventually_exponent_nat_mul n 1).mono fun i e g z => by rw [mul_one] at e; simp [weight, ω, e, pow_mul, mul_comm (n : ℝ), NNReal.rpow_mul]

variable (p) in
def ZerosIn (τ : σ → H → P → ℝ≥0) (X : Set (H × P)) : Prop := ∃ r : H → P → ℝ≥0, (∀ (γ : Δ) g z, r (γ • g) (γ • z) = r g z) ∧ r ≤ 1 ∧
  (∀ x ∉ X, r x.1 x.2 = 1) ∧ (∃ ν ∈ powers H p, IsNef fun _ : σ => ν.ω * r) ∧ ∀ᶠ t in atTop, ∀ᶠ i in σ.𝒰, ∀ g z, r g z ^ expo t i ≤ τ i g z

theorem ZerosIn.lat_le [Nonempty κ] (h : ∀ k, ZerosIn p (B k) (X k)) (d : ∀ x, ∃ k, x ∉ X k) (L : Label K P Δ H) :
    ∃ ν ∈ powers H p, ∀ j ρ, IsGood p j ρ → L.lat (j * ν.cocycle 1) (ρ * ν.weight 1) ≤ ⨆ k, L.lat (j * ν.cocycle 1) (ρ * ν.weight 1 * B k) := by
  choose r i l o n e using h
  choose μ m n using n
  obtain ⟨ν, m, u⟩ := exists_nef_add fun k => (tame_of_mem_powers (m k)).neg
  obtain ⟨t, e⟩ := (tendsto_natCast_atTop_atTop.eventually (eventually_all.2 e)).exists
  obtain ⟨N, x, y⟩ := ((eventually_gt_atTop (Fintype.card κ * t)).and (eventually_ge_atTop t)).exists
  have a (k) : IsNef fun (_ : σ) g z => ν.ω g z * r k g z := by convert (u k).isNef_ω.mul (n k) using 4; simp [mul_assoc]
  have c (g z) : Finset.univ.sup (ν.ω g z * r · g z) = ν.ω g z := let ⟨k, x⟩ := d (g, z)
    (Finset.sup_le fun k _ => mul_le_of_le_one_right' (l k g z)).antisymm (Finset.le_sup_of_le (Finset.mem_univ k) (by simp [o k _ x]))
  have s := splits_sup a (t := fun _ => t) (w := N) (by simp) (by simp; norm_cast)
  simp only [c] at s
  have w (k) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, (ν.ω g z * r k g z) ^ expo t i * ν.ω g z ^ expo (N - t) i = ν.weight N i g z * r k g z ^ expo t i :=
    (eventually_exponent_eq_add_sub t.cast_nonneg (Nat.cast_le.2 y)).mono fun i e g z => by simp only [Line.weight, e]; ring
  refine ⟨_, nsmul_mem m N, fun j ρ h => ?_⟩
  have x := (Cocycle.Same.refl j).mul (ν.same_nsmul N)
  have y := (Akin.refl ρ).mul (.of_eq (ν.weight_nsmul N))
  simp only [Label.lat_congr x y, Label.lat_congr x (y.mul (.refl _))]
  refine (s.lat_le L h (m.1.isNef _) (fun k => ((a k).power (.expo _)).mul (m.1.isNef _)) (ν.keeps_weight N) (fun k => ?_)
    fun k => (w k).mono fun i w g z => (w g z).trans_le (mul_le_of_le_one_right' (pow_le_one' (l k g z) _))).trans (iSup_mono fun k => Label.lat_mono ?_)
  · refine .congr ?_ ((w k).mono fun i w => (funext₂ w).symm)
    exact (ν.keeps_weight N).mul_right (.of_invariant (by simp [i]))
  · filter_upwards [w k, e k] with i w e g z
    simp only [Pi.mul_apply, w, mul_assoc]; gcongr; exact e g z

theorem IsVertical.ω_neg_le (h : IsVertical Δ δ) (o : 0 ≤ δ) (g z) : (-vert Δ δ).ω g z ≤ 1 :=
  NNReal.rpow_le_one_of_one_le_of_nonpos one_lt_ell.le (by simpa [h] using o g z)

theorem IsVertical.zerosIn (h : IsVertical Δ δ) (o : 0 ≤ δ) : ZerosIn p ((-vert Δ δ).weight (σ := σ) 1) {x | δ x.1 x.2 ≠ 0} :=
  let ⟨ν, m, n⟩ := (tame_vert p δ).neg.exists_nef
  ⟨_, by simp [Line.ω, h, h.smul], h.ω_neg_le o, by simp +contextual [Line.ω, h], ⟨ν, m, by convert n.isNef_ω (σ := σ); ext g z : 2; simp⟩,
    (eventually_ge_atTop 1).mono fun t k => (scaledExponent_mono k).mono fun i k g z => pow_le_pow_right_of_le_one' (h.ω_neg_le o g z) k⟩

theorem IsLogEdge.zerosIn (h : IsLogEdge ψ) (x : a.TameCanon p) (y : b.TameCanon p) :
    ZerosIn p (logWeight (σ := σ) a b ψ) (graphTube a b (support ψ)) := by
  classical
  have m := measurableSet_support h.measurable
  obtain ⟨ν, -, t, n⟩ := exists_nef_graphsOf a b p m h.compact h.sparse
  obtain ⟨μ, o, k⟩ := (t x y).neg.exists_nef
  obtain ⟨C, l⟩ := h.finite.bddAbove
  choose ε e using Flat.exists_nearest a b h.sparse
  have c (g z) := (e g z).graphsOf subset_rfl Flat.logGap_of_far
  refine ⟨graphsOf a b (support ψ) logGap, graphProd_smul a b (by simp), fun g z => ?_, fun x n => ?_, ⟨μ, o, ?_⟩, ?_⟩
  · rw [c]; split_ifs <;> simp
  · rw [c]; exact ite_eq_right_iff.2 fun u => (logGap_le_one ..).eq_of_not_lt fun l => n ⟨_, u, l⟩
  · convert k.isNef_ω.mul (((ν.isMetric_ω (σ := σ)).toIsWeight.mul (Flat.isWeight_graphsOf a b m h.compact)).isNef (n _ le_rfl)) using 4
    simp [mul_assoc]
  · filter_upwards [eventually_ge_atTop C] with t u
    filter_upwards [h.finite.eventually_all.2 fun r m => scaledExponent_mono (σ := σ) ((l m).trans u)] with i u g z
    rw [c, (e g z).logWeight subset_rfl]
    split_ifs with v
    exacts [pow_le_pow_right_of_le_one' (by simp) (u _ ⟨_, rfl⟩), by simp [notMem_support.1 v]]

theorem ZerosIn.lat_le_sup (h : ∀ k, ZerosIn p (B k) (X k)) (v : IsVertical Δ δ) (o : 0 ≤ δ) (e : ∀ x, (∀ k, x ∈ X k) → δ x.1 x.2 = 0) (L : Label K P Δ H) :
    ∃ ν ∈ powers H p, ∀ j ρ, IsGood p j ρ → L.lat (j * ν.cocycle 1) (ρ * ν.weight 1) ≤
      L.lat (j * ν.cocycle 1) (ρ * ν.weight 1 * (-vert Δ δ).weight 1) ⊔ ⨆ k, L.lat (j * ν.cocycle 1) (ρ * ν.weight 1 * B k) := by
  simpa only [iSup_option, Option.elim] using! lat_le (p := p) (B := fun k : Option κ => k.elim _ B) (X := fun k => k.elim _ X) (Option.rec (v.zerosIn o) h)
    (fun x => not_forall.1 fun k => k none (e x (k <| some ·))) L

end SteinbergRankThree.Bundles
