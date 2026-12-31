import Gln.GaussianModel.SteinbergForms.Crossing.Depth.DeepLattice

noncomputable section
namespace SteinbergForms.Lifting
open GaussianFoundations CategoryTheory Limits Degrees Filter Topology RankTwoForms Finset Nets Asymptotics
open RamanujanBound hiding len len_nonneg len_add
open ValuedField

theorem isoError_eq_sub {C : Type*} [Category* C] [Abelian C] [SemiLength C] {X Y : C} (f : X ⟶ Y) : isoError f = RamanujanBound.len X + RamanujanBound.len Y - 2 * rank f := by
  rw [isoError, len_kernel, len_cokernel]; ring

theorem rk_image_add {L : Lin} [Ranked L] {ι κ : Type} [Finite ι] [Finite κ] (f : L.Map ι κ) (X) : rk (f.image X) + rk (X ⊓ f.ker) = rk X := by
  linarith [f.rk_exact X]

theorem dist_eq_rk_inf {L : Lin} [Ranked L] {ι : Type} [Finite ι] (X Y : L.Sub ι) : dist X Y = rk X + rk Y - 2 * rk (X ⊓ Y) := by
  rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y]; ring

section
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Fintype κ] [DecidableEq κ] {n W : ℕ} {A : Nets κ n} {S : ι → A.Parts} {ν : Sides ι κ} {F : Functional S ν W}

variable (K S) in
structure Piece where
  {σ : (κ → ℕ) → Type}
  [finite : ∀ a, Finite (σ a)]
  {R : Rep K A.degrees σ}
  {V : ∀ a, K.Sub (σ a)}
  adic : R.IsAdic S
  stable : R.Stable V

namespace Piece
attribute [instance] finite
variable (M N : Piece K S)

def number (F : Functional S ν W) : ℝ := F.number (A.degrees.depthRanks M.R.act M.V)
def defect (W : ℕ) : ℝ := A.defect W M.stable.mod
def size (W : ℕ) : ℝ := ∑ a ∈ window κ W, rk (M.V a)

theorem defect_nonneg (W) : 0 ≤ M.defect W := A.defect_nonneg ..
theorem size_eq (W) : A.size W M.stable.mod = M.size W := by simp [size, Nets.size]
theorem lattice : M.R.Lattice M.V fun a => lat (M.V a) := M.adic.lattice M.stable

theorem number_eq : M.lattice.number F = M.number F := limsup_congr ((eventually_ge_atTop 0).mono fun _ p => by simp only [M.lattice.ranks_cut p])

theorem abs_number_sub_le (long : F.IsLong) {θ} (p : 0 < θ) : |M.number F - F (M.lattice.cut θ).mod.ranks / θ| ≤ W * (A.defect W (M.lattice.cut θ).mod / θ) :=
  M.number_eq (F := F) ▸ M.lattice.abs_number_sub_le M.adic long p

theorem abs_number_le (long : F.IsLong) : |M.number F| ≤ W * M.defect W + W * M.size W := by
  refine M.size_eq W ▸ ge_of_tendsto (((M.lattice.tends.defect W).const_mul _).add ((M.lattice.tends.size W).const_mul _)) ((eventually_gt_atTop 0).mono fun θ p => ?_)
  have := div_le_div_of_nonneg_right (F.valid.abs_le (M.adic.tors (P := M.lattice.cut θ) fun _ => le_rfl)) p.le
  have e := abs_sub_abs_le_abs_sub (M.number F) (F (M.lattice.cut θ).mod.ranks / θ)
  rw [abs_div, abs_of_pos p] at e
  dsimp only [id]; linear_combination e + this + M.abs_number_sub_le long p

structure Hom where
  app (a) : K.Map (M.σ a) (N.σ a)
  comm : M.R.Commutes N.R app M.V
  le (a) : (app a).image (M.V a) ≤ N.V a

namespace Hom
variable {M N} (φ : M.Hom N)

def error (a : κ → ℕ) : ℝ := rk (M.V a) + rk (N.V a) - 2 * rk ((φ.app a).image (M.V a))
abbrev image : Piece K S := ⟨N.adic, M.stable.image φ.comm⟩
abbrev kernel : Piece K S := .mk (V := fun a => M.V a ⊓ (φ.app a).ker) M.adic (M.stable.preimage φ.comm .bot)

theorem lattice : M.R.Lattice M.V fun a => lat (M.V a) ⊓ (φ.app a).submodulePreimage (lat (N.V a)) :=
  ⟨M.stable, M.lattice.stable.preimage ((φ.comm.map sub).mono fun _ => lat_le_sub _) N.lattice.stable, fun _ => inf_le_left.trans_within (lat_within_ball ..),
    fun a => by simpa using Lin.Map.image_le_iff.1 (φ.le a)⟩

theorem sends {X X'} (h : M.R.Lattice M.V X) (k : N.R.Lattice N.V X') (l : ∀ a, (φ.app a).act (X a) ≤ X' a) (θ) :
    (h.cut θ).Sends (k.cut θ) fun a => sub.onMap (φ.app a) :=
  ((φ.comm.map sub).mono fun a => span_le_iff.1 (h.span_eq a).le).sends l fun a => (act_twist ..).trans_le (twist_le_twist le_rfl (l a))

theorem abs_homology_sub_le {r a} {x : Fin r → A.B} (h : A.degrees.IsChain a x) :
    |M.stable.mod.homology a x - N.stable.mod.homology a x| ≤ ∑ I : Finset (Fin r), φ.error (a #I) := by
  simpa [isoError_eq_sub, error] using Mod.abs_homology_sub_le h (φ.comm.sends (P := M.stable.pair) (Q := N.stable.pair) φ.le (by simp)).hom

end Hom

theorem exists_quot : ∃ (R : Rep K A.degrees M.σ) (π : ∀ a, K.Map (M.σ a) (M.σ a)), R.IsAdic S ∧ M.R.Commutes R π ⊤ ∧ (∀ a b s, R.act a b s = (π b).comp (M.R.act a b s)) ∧
    ∀ a, (π a).ker = M.V a ∧ (π a).act (ball 0) ≤ ball 0 ∧ ∀ x, π a x - x ∈ M.V a := by
  have k (a) : ∃ π : K.Map (M.σ a) (M.σ a), π.ker = M.V a ∧ π.act (ball 0) ≤ ball 0 ∧ ∀ x, π x - x ∈ M.V a := by
    obtain ⟨e, mem, fix, int⟩ := exists_proj_act (ball 0) (M.V a)
    exact ⟨1 - e, by ext x; simpa [sub_eq_zero] using ⟨fun h => h ▸ mem x, fun h => (fix x h).symm⟩, (act_sub_le ..).trans (by simp [int]), by simpa using mem⟩
  choose π ker int mem using k
  have c {a b s} (m : s ∈ A.hom a b) (x) : π b (M.R.act a b s (π a x)) = π b (M.R.act a b s x) := by
    simpa [sub_eq_zero] using (ker b).ge (M.stable.mem m (mem a x))
  refine ⟨⟨fun a b s => (π b).comp (M.R.act a b s), fun h k => ?_, fun h k => ?_⟩, π, ⟨⟨fun i => (M.adic.small i).imp fun δ h => ⟨h.1, fun a X => ?_⟩⟩, fun m => ?_⟩,
    fun _ _ _ x m _ => (c m x).symm, fun _ _ _ => rfl, fun a => ⟨ker a, int a, mem a⟩⟩
  · ext1; simp [M.R.act_add h k]
  · ext1; simp [M.R.act_mul h k, c h]
  · dsimp only; grw [act_comp, h.2, act_twist, act_comp]
  · dsimp only; grw [act_comp, M.adic.integral m, int]

variable (ι κ n W) in
theorem lattice_near : ∃ C : ℕ, ∀ {K : Lin} [Tensor K] [ValuedField K] {A : Nets κ n} {S : ι → A.Parts} {ν} {F : Functional S ν W} {M N : Piece K S} (φ : M.Hom N) {X X'}
    (h : M.R.Lattice M.V X) (k : N.R.Lattice N.V X'), F.IsLong → (∀ a, (φ.app a).act (X a) ≤ X' a) →
    |h.number F - k.number F| ≤ W * M.defect W + W * N.defect W + C * (N.defect C + ∑ a ∈ window κ C, φ.error a) := by
  refine (Functional.nearIso.{1} ι κ n W).imp fun C near K _ _ A S ν F M N φ X X' h k long l => ?_
  have s := φ.sends h k l
  have t (a) : Tendsto (fun θ => isoError ((s θ).hom.app a) / θ) atTop (𝓝 (φ.error a)) := by
    simp only [isoError_eq_sub, sub_div, add_div, mul_div_assoc]
    convert ((h.tends.len a).add (k.tends.len a)).sub (((tendsto_len_twist (l a) (k.bounded a)).congr'
      (f₂ := fun θ => rank ((s θ).hom.app a) / θ) ((eventually_ge_atTop 0).mono fun θ p => by simp [abs_of_nonneg p, Lin.Map.act])).const_mul 2) using 2
    all_goals simp [Hom.error, h.span_eq]
  refine ge_of_tendsto ((((h.tends.defect W).const_mul _).add ((k.tends.defect W).const_mul _)).add
    (((k.tends.defect C).add (tendsto_finsetSum _ fun a _ => t a)).const_mul _)) ((eventually_gt_atTop 0).mono fun θ p => ?_)
  have a := abs_le.1 (h.abs_number_sub_le M.adic long p)
  have b := abs_le.1 (k.abs_number_sub_le N.adic long p)
  have c := abs_le.1 (near F (s θ).hom (M.adic.tors fun _ => le_rfl) (N.adic.tors fun _ => le_rfl))
  simp only [id, ← sum_div, abs_le]
  exact ⟨by linear_combination a.1 + b.2 + c.1 / θ, by linear_combination a.2 + b.1 + c.2 / θ⟩

theorem Hom.lattice_add {M N : Piece K S} (φ : M.Hom N) (long : F.IsLong) : ∃ (X X' : _) (h : M.R.Lattice φ.kernel.V X) (k : N.R.Lattice φ.image.V X'),
    (∀ a, X a ≤ ball 0) ∧ (∀ a, X' a ≤ ball 0) ∧ |φ.lattice.number F - h.number F - k.number F| ≤ W * (M.defect W + 2 * (φ.kernel.defect W + φ.image.defect W)) := by
  have m := φ.lattice
  have c := (φ.comm.map sub).mono fun a => span_le_iff.1 (m.span_eq a).le
  have le (a) : (φ.app a).act (lat (M.V a) ⊓ (φ.app a).submodulePreimage (lat (N.V a))) ≤ ball 0 := (Lin.Map.image_le_iff.2 inf_le_right).trans (lat_le_ball _)
  have h : M.R.Lattice φ.kernel.V _ := ⟨φ.kernel.stable, m.stable.preimage c .bot, fun a => inf_le_left.trans_within (m.bounded a), fun a => by
    rw [GaussianFoundations.Hom.map_inf, m.span_eq]; simp⟩
  have k : N.R.Lattice φ.image.V _ := ⟨φ.image.stable, m.stable.image c, fun a => (le a).within, fun a => by
    conv_rhs => dsimp only; rw [← m.span_eq a]
    simp⟩
  refine ⟨_, _, h, k, fun a => inf_le_left.trans (inf_le_left.trans (lat_le_ball _)), le,
    ge_of_tendsto (((m.tends.defect W).add (((h.tends.defect W).add (k.tends.defect W)).const_mul 2)).const_mul _) ((eventually_gt_atTop 0).mono fun θ p => ?_)⟩
  have ex := (Rep.Pair.sends_one (P := h.cut θ) (Q := m.cut θ) (fun _ => inf_le_left) fun _ => twist_le_twist le_rfl inf_le_left).isShort
    (c.sends (P := m.cut θ) (Q := k.cut θ) (fun _ => le_rfl) fun _ => (act_twist ..).le) (fun a => ?_) (fun a => ?_) fun _ => le_sup_left
  · have a := abs_le.1 (m.abs_number_sub_le M.adic long p)
    have b := abs_le.1 (h.abs_number_sub_le M.adic long p)
    have c := abs_le.1 (k.abs_number_sub_le N.adic long p)
    have d := abs_le.1 (F.valid.ext (M.adic.tors fun _ => le_rfl) ex.ext)
    simp only [id, abs_le]
    exact ⟨by linear_combination a.1 + b.2 + c.2 + d.1 / θ, by linear_combination a.2 + b.1 + c.1 + d.2 / θ⟩
  all_goals
    dsimp only
    generalize lat (M.V a) ⊓ (φ.app a).submodulePreimage (lat (N.V a)) = X
  · have e : (sub.onMap (φ.app a)).preimage ((⊥ : ∀ a, K.Mod (N.σ a)) a) = sub (φ.app a).ker := by simp
    rw [e, GaussianFoundations.Hom.map_inf, twist_sub]; exact le_inf (by simp) (inf_le_left.trans inf_le_right)
  · change _ = X ⊓ (φ.app a).submodulePreimage (twist |θ| ((φ.app a).act X))
    rw [← act_twist, preact_act]
    rw [sup_comm (twist _ _), ← inf_sup_assoc_of_le _ (twist_le X (abs_nonneg θ))]; simp

end Piece
end

namespace Piece
variable {Λ ι κ : Type} [Fintype κ] [DecidableEq κ] {n W : ℕ} {K K' K'' : Λ → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] [∀ i, Tensor (K' i)]
  [∀ i, ValuedField (K' i)] [∀ i, Tensor (K'' i)] [∀ i, ValuedField (K'' i)] {A : Λ → Nets κ n} {S : ∀ i, ι → (A i).Parts} {l : Filter Λ} {u f g : Λ → ℝ}

theorem _root_.Asymptotics.IsLittleO.of_abs_le (h : g =o[l] u) (le : ∀ i, |f i| ≤ g i) : f =o[l] u := (IsBigO.of_norm_le le).trans_isLittleO h

variable (l u) in
def Regular (M : ∀ i, Piece (K i) (S i)) : Prop := ∀ W, (fun i => (M i).defect W) =o[l] u

variable (l u) in
structure Like (M : ∀ i, Piece (K i) (S i)) (N : ∀ i, Piece (K' i) (S i)) : Prop where
  rank (a) : (fun i => rk ((M i).V a) - rk ((N i).V a)) =o[l] u
  defect (V) : (fun i => (M i).defect V - (N i).defect V) =o[l] u
  number {V : ℕ} {ν : Λ → Sides ι κ} {F : ∀ i, Functional (S i) (ν i) V} : Regular l u N → (∀ i, (F i).IsLong) → (fun i => (M i).number (F i) - (N i).number (F i)) =o[l] u

namespace Like
variable {M : ∀ i, Piece (K i) (S i)} {N : ∀ i, Piece (K' i) (S i)} {P : ∀ i, Piece (K'' i) (S i)}

theorem regular (h : Like l u M N) (r : Regular l u N) : Regular l u M := fun W => by simpa using (h.defect W).add (r W)

theorem symm (h : Like l u M N) : Like l u N M :=
  ⟨fun a => (h.rank a).symm, fun W => (h.defect W).symm, fun r long => (h.number (fun W => by simpa using (r W).sub (h.defect W)) long).symm⟩

theorem trans (h : Like l u M N) (k : Like l u N P) : Like l u M P :=
  ⟨fun a => (h.rank a).triangle (k.rank a), fun W => (h.defect W).triangle (k.defect W), fun r long => (h.number (k.regular r) long).triangle (k.number r long)⟩

end Like

variable {M N P : ∀ i, Piece (K i) (S i)} {ν : Λ → Sides ι κ} {F : ∀ i, Functional (S i) (ν i) W}

theorem Regular.lattice (r : Regular l u M) (long : ∀ i, (F i).IsLong) {X : ∀ i, _} (h : ∀ i, (M i).R.Lattice (M i).V (X i)) (le : ∀ i a, X i a ≤ ball 0) :
    (fun i => (h i).number (F i) - (M i).number (F i)) =o[l] u := by
  obtain ⟨C, near⟩ := lattice_near ι κ n W
  refine ((((r W).const_mul_left (W : ℝ)).add ((r W).const_mul_left (W : ℝ))).add ((r C).const_mul_left (C : ℝ))).of_abs_le fun i => ?_
  simpa [Hom.error, two_mul, number_eq] using near (M := M i) (N := M i) ⟨fun _ => 1, Rep.commutes_one, by simp⟩ (h i) (M i).lattice (long i) fun a => by
    simpa using le_lat_iff.2 ⟨((h i).span_eq a).le, le i a⟩

theorem like_of_hom (φ : ∀ i, (M i).Hom (N i)) (h : ∀ a, (fun i => (φ i).error a) =o[l] u) : Like l u M N := by
  have d (W) : (fun i => (M i).defect W - (N i).defect W) =o[l] u := by
    simp only [defect, Nets.defect, ← sum_sub_distrib]
    exact .fun_sum fun a _ => .fun_sum fun k _ => (IsLittleO.fun_sum fun _ _ => h _).of_abs_le fun i => (φ i).abs_homology_sub_le ((A i).isChain a k)
  refine ⟨fun a => (h a).of_abs_le fun i => ?_, d, fun {W _ F} r long => ?_⟩
  · rw [Hom.error, abs_le]; constructor <;> linarith [rk_mono ((φ i).le a), ((φ i).app a).rk_image_le ((M i).V a)]
  have m : Regular l u M := fun W => by simpa using (d W).add (r W)
  obtain ⟨C, near⟩ := lattice_near ι κ n W
  refine (m.lattice long (fun i => (φ i).lattice) fun _ _ => inf_le_left.trans (lat_le_ball _)).symm.triangle ?_
  simp only [← number_eq]
  exact ((((m W).const_mul_left _).add ((r W).const_mul_left _)).add (((r C).add (.fun_sum fun a _ => h a)).const_mul_left _)).of_abs_le fun i =>
    near (φ i) _ _ (long i) fun _ => Lin.Map.image_le_iff.2 inf_le_right

theorem like_of_near {V : ∀ i, _} (s : ∀ i, (M i).R.Stable (V i)) (h : ∀ a, (fun i => dist (V i a) ((M i).V a)) =o[l] u) : Like l u (fun i => ⟨(M i).adic, s i⟩) M := by
  let N (i) : Piece (K i) (S i) := ⟨(M i).adic, (s i).inf (M i).stable⟩
  refine .trans (N := N) (.symm ?_) ?_ <;> refine like_of_hom (fun i => ⟨fun _ => 1, Rep.commutes_one, by simp [N]⟩) fun a => (h a).of_abs_le fun i => ?_
  all_goals
    simp only [Hom.error, N, Lin.Map.image_one, Pi.inf_apply, abs_le, dist_eq_rk_inf]
    constructor <;> linarith [rk_mono (inf_le_left : V i a ⊓ (M i).V a ≤ _), rk_mono (inf_le_right : V i a ⊓ (M i).V a ≤ _)]

theorem like_of_kernels (φ : ∀ i, (M i).Hom (N i)) (ψ : ∀ i, (M i).Hom (P i)) (h : ∀ a, (fun i => dist ((φ i).kernel.V a) ((ψ i).kernel.V a)) =o[l] u) :
    Like l u (fun i => (φ i).image) fun i => (ψ i).image := by
  choose R π adic comm act k using fun i => exists_quot ⟨(M i).adic, (φ i).kernel.stable.inf (ψ i).kernel.stable⟩
  let Q (i) : Piece (K i) (S i) := ⟨adic i, (M i).stable.image ((comm i).mono le_top)⟩
  have key {N : ∀ i, Piece (K i) (S i)} (χ : ∀ i, (M i).Hom (N i)) (lo : ∀ i a, (φ i).kernel.V a ⊓ (ψ i).kernel.V a ≤ (χ i).kernel.V a)
      (hi : ∀ i a, (χ i).kernel.V a = (φ i).kernel.V a ∨ (χ i).kernel.V a = (ψ i).kernel.V a) : Like l u Q fun i => (χ i).image := by
    have e (i a x) : (χ i).app a (π i a x) = (χ i).app a x := by simpa [sub_eq_zero] using (Lin.Sub.mem_inf.1 (lo i a ((k i a).2.2 x))).2
    have im (i a) : ((χ i).app a).image ((π i a).image ((M i).V a)) = ((χ i).app a).image ((M i).V a) := by ext; simp [e]
    refine like_of_hom (fun i => ⟨(χ i).app, fun a b s x m mem => ?_, fun a => (im i a).le⟩) fun a => (h a).of_abs_le fun i => ?_
    · obtain ⟨x, l, rfl⟩ := Lin.Map.mem_image.1 mem
      simpa [Q, act, e] using (congrArg ((χ i).app b) (comm i (x := x) m Lin.Sub.mem_top)).symm.trans ((e ..).trans ((χ i).comm m l))
    · have p := rk_image_add (π i a) ((M i).V a)
      have q := rk_image_add ((χ i).app a) ((M i).V a)
      rw [(k i a).1, inf_eq_right.2 (show ((φ i).kernel.V ⊓ (ψ i).kernel.V) a ≤ (M i).V a from inf_le_left.trans inf_le_left)] at p
      have x := rk_mono (lo i a)
      have y : rk ((χ i).kernel.V a) + rk ((φ i).kernel.V a ⊓ (ψ i).kernel.V a) ≤ rk ((φ i).kernel.V a) + rk ((ψ i).kernel.V a) := by
        obtain e | e := hi i a <;> rw [e]
        exacts [add_le_add le_rfl (rk_mono inf_le_right), (add_comm ..).trans_le (add_le_add (rk_mono inf_le_left) le_rfl)]
      simp only [Hom.error, Q, im, abs_le, dist_eq_rk_inf, Pi.inf_apply] at p x y ⊢
      constructor <;> linarith
  exact (key φ (fun _ _ => inf_le_left) fun _ _ => .inl rfl).symm.trans (key ψ (fun _ _ => inf_le_right) fun _ _ => .inr rfl)

theorem Hom.defect_le {K : Lin} [Tensor K] [ValuedField K] {A : Nets κ n} {S : ι → A.Parts} {M N : Piece K S} (φ : M.Hom N) (W) :
    φ.kernel.defect W ≤ M.defect W + φ.image.defect W ∧ M.defect W ≤ φ.kernel.defect W + φ.image.defect W ∧ φ.image.defect W ≤ φ.kernel.defect W + M.defect W :=
  A.defect_short W <| (Rep.Pair.sends_one (P := φ.kernel.stable.pair) (Q := M.stable.pair) (fun _ => inf_le_left) le_rfl).isShort
    (φ.comm.sends (P := M.stable.pair) (Q := φ.image.stable.pair) (fun _ => le_rfl) (by simp)) (by simp) (by simp) (by simp)

theorem number_add (φ : ∀ i, (M i).Hom (N i)) (long : ∀ i, (F i).IsLong) (p : Regular l u fun i => (φ i).kernel) (q : Regular l u fun i => (φ i).image) :
    (fun i => (M i).number (F i) - (φ i).kernel.number (F i) - (φ i).image.number (F i)) =o[l] u := by
  choose X X' h k a b le using fun i => (φ i).lattice_add (long i)
  have r : Regular l u M := fun W => ((p W).add (q W)).of_abs_le fun i => (abs_of_nonneg (defect_nonneg ..)).trans_le ((φ i).defect_le W).2.1
  refine (((((((p W).add (q W)).const_mul_left (3 * W : ℝ)).of_abs_le fun i => (le i).trans ?_).add (p.lattice long h a)).add (q.lattice long k b)).sub
    (r.lattice long (fun i => (φ i).lattice) fun _ _ => inf_le_left.trans (lat_le_ball _))).congr_left fun _ => by ring
  linear_combination (W : ℝ) * ((φ i).defect_le W).2.1

end Piece
end SteinbergForms.Lifting
