import Gln.Motives.AbelianVarieties.Shtukas.Positivity.RealDigitState
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Frames
import Gln.Motives.AbelianVarieties.Shtukas.State.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct

structure Setting (W : HeightedPlaceSystem) (I : Index) (m : Motive) where
  X : Colours W
  K : ℝ
  F : X.RealForm m.V m.tr
  cover : X.IsCover K
  p : ℕ
  prime : p.Prime
  notMem : p ∉ m.V.S
  a : ℕ
  large : 12 * K ≤ a
  j₀ : I → ℕ
  size_pow : I.HasSize (fun i => (p : ℝ) ^ j₀ i) a
  x₀ : I → ℕ
  odd (i) : Odd (x₀ i)
  admissible : I.Admissible fun i => x₀ i
  M : I → ℕ
  M_pos (i) : 0 < M i
  size_M : I.HasSize (fun i => M i) 3

def anIndex : Index :=
  ⟨ℕ, hyperfilter ℕ, fun k => k + 1, fun k => by simp,
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).mono_left Nat.hyperfilter_le_atTop⟩

instance (m : Motive) : Module.Free ℤ_[2] m.O := (m.small anIndex).free
instance (m : Motive) : Module.Finite ℤ_[2] m.O := (m.small anIndex).finite
instance (m : Motive) : Nontrivial m.O := (m.small anIndex).nontrivial

namespace Setting
variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

def x (i : I) : ℕ := S.p ^ S.j₀ i * S.x₀ i

def top : ℕ := 2 * S.a + 100 + S.F.d * (S.a + 3 * S.F.d)

def n (i : I) : ℕ := ⌊100 * S.top * I.U i / Real.log 2⌋₊

def t (τ : ℝ) (i : I) : ℕ := min ⌊τ * I.U i / Real.log 2⌋₊ (S.n i)

def k : ℕ := S.F.d * S.F.d

abbrev A : Type := m.O × (Fin S.k → ℤ_[2])

def flat (g : Matrix (Fin S.F.d) (Fin S.F.d) ℝ) (l : Fin S.k) : ℝ := g (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2

def vec (i : I) (u : ℝ) (θ : S.X.Γ) : S.A := (m.V.ρ θ.2, fun l => (round (S.M i * u * S.flat (S.F.π θ.1) l) : ℤ))

def unit (l : Fin S.k) : S.A := (0, Pi.single l 1)

def turn (Θ : m.O →ₗ[ℤ_[2]] m.O) (N : Matrix (Fin S.k) (Fin S.k) ℤ) : S.A →ₗ[ℤ_[2]] S.A :=
  Θ.prodMap (Matrix.mulVecLin (N.map Int.cast))

def form (i : I) (z : m.O) (w : Fin S.k → ℝ) : S.A →ₗ[ℤ_[2]] ℤ_[2] :=
  (2 * (S.M i : ℤ) ^ 2) • (formAt m.tr z ∘ₗ .fst _ _ _) -
    ∑ l, (round (S.M i * S.x i * w l) : ℤ) • (LinearMap.proj l ∘ₗ LinearMap.snd ℤ_[2] m.O (Fin S.k → ℤ_[2]))

section Coefficients
variable {B Out : Type} [AddCommGroup B] [Module ℤ_[2] B] [AddCommGroup Out] [Module ℤ_[2] Out]
  (e : S.A ⊗[ℤ_[2]] B ≃ₗ[ℤ_[2]] Out)

def dir (i : I) (z : S.A) : Res ℤ_[2] B (S.n i) →+ Res ℤ_[2] Out (S.n i) :=
  Res.map (S.n i) (e.toLinearMap ∘ₗ TensorProduct.mk ℤ_[2] S.A B z)

def mark (i : I) (z : S.A) (y : W.Flag (Res ℤ_[2] B (S.n i))) : W.Flag (Res ℤ_[2] Out (S.n i)) :=
  (List.finRange S.k).foldr (fun l acc => (W.along (S.dir e i (S.unit l)) y + acc : GaussianFoundations.Flag _)) (W.along (S.dir e i z) y)

open Classical in
def marks (y : ∀ i, W.Flag (Res ℤ_[2] B (S.n i))) (i : I) (u : ℝ) (θ : S.X.Γ) : W.Flag (Res ℤ_[2] Out (S.n i)) :=
  if θ.2 ∈ m.V.frame then (((∫ v, m.V.raw m.V.frame (S.x i) v)⁻¹ : ℝ) • S.mark e i (S.vec i (max 0 (min u 2)) θ) (y i)) else 0

def avg (y : ∀ i, W.Flag (Res ℤ_[2] B (S.n i))) (x' s : I → ℝ) (a b : I → S.X.Γ) (i : I) :
    W.Flag (Res ℤ_[2] Out (S.n i)) := S.X.mean (x' i) (s i) fun u θ => S.marks e y i u (a i * θ * b i)

end Coefficients

def β (τ : ℝ) (i : I) : W.Flag (Res ℤ_[2] ℤ_[2] (S.n i)) := W.β ℤ_[2] (S.n i) (S.t τ i)

abbrev rid : S.A ⊗[ℤ_[2]] ℤ_[2] ≃ₗ[ℤ_[2]] S.A := TensorProduct.rid _ _

def P (s : I → ℝ) (τ : ℝ) : ∀ i, W.Flag (Res ℤ_[2] S.A (S.n i)) := S.avg S.rid (S.β τ) (fun i => S.x i) s 1 1

def RescaledSpreadFlag (s : I → ℝ) (τ : ℝ) (i : I) : W.Flag (Res ℤ_[2] m.O (S.n i)) := @HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul (Module.finrank ℤ_[2] m.O : ℝ)⁻¹ <|
  W.move (Shtuka.resEquiv (S.n i) (TensorProduct.rid ℤ_[2] m.O)) 
    (m.V.spread W m.V.frame (S.x i) (s i / Module.finrank ℤ_[2] m.O) (S.β τ i))

def Z (δ : I → ℝ) (τ : ℝ) (i : I) : W.Flag (Res ℤ_[2] m.O (S.n i)) :=
  (((Module.finrank ℤ_[2] m.O : ℝ)⁻¹ : ℝ) • m.V.shtuka W (δ i) (S.n i) (S.t τ i))

def Lo (δ : I → ℝ) (τ : ℝ) (i : I) : W.Flag (Res ℤ_[2] S.A (S.n i)) :=
  W.along (Res.map (S.n i) (.inl _ _ _)) (S.Z δ (τ + S.a - 3) i)

def one (i : I) : S.A := ((S.x i : m.O), fun l => (round (S.M i * S.flat 1 l) : ℤ))

def ResidueFlag (τ : ℝ) (i : I) : W.Flag (Res ℤ_[2] S.A (S.n i)) :=
  W.along (S.dir S.rid i (S.one i)) (((Module.finrank ℤ_[2] m.O : ℝ)⁻¹ : ℝ) • S.β τ i)

theorem x_pos (i : I) : 0 < S.x i := Nat.mul_pos (pow_pos S.prime.pos _) (S.odd i).pos

theorem size_x : I.HasSize (fun i => S.x i) S.a := by
  have h : I.HasSize (fun i => S.x₀ i) 0 := S.admissible.hasSize
  simpa [x] using S.size_pow.mul h

theorem twelve_le : 12 ≤ S.a := by
  have := S.cover.one_le
  have := S.large
  exact_mod_cast (show (12 : ℝ) ≤ S.a by linarith)

abbrev flags : Flags W I m where
  n := S.n
  k := S.k
  a := S.a
  top := S.top
  le_top := Nat.le_add_right _ _
  x i := S.x i
  x_pos i := Nat.cast_pos.2 (S.x_pos i)
  size_x := S.size_x
  three_le := le_trans (by norm_num) S.twelve_le
  β τ := S.β τ
  P s τ := S.P s τ
  Zx s τ := S.RescaledSpreadFlag s τ
  Z δ τ := S.Z δ (τ + S.a)
  Lo δ τ := S.Lo δ τ
  Un τ := S.ResidueFlag τ
  T j i := (((j.unpair.1 + 1 : ℝ)⁻¹ : ℝ) • S.β j.unpair.2 i)

def Over (a : I → S.X.Γ) : Prop := ∀ᶠ i in I.𝒰, (a i).1 ∈ S.F.H ∧ (a i).2 ∈ m.V.G

structure Fit (x' s : I → ℝ) (a b : I → S.X.Γ) : Prop where
  size : ∃ c > 0, I.HasSize x' c
  pos (i) : 0 < s i
  left : S.Over a
  right : S.Over b

structure Averages {B Out : Type} [AddCommGroup B] [Module ℤ_[2] B] [AddCommGroup Out] [Module ℤ_[2] Out]
    (e : S.A ⊗[ℤ_[2]] B ≃ₗ[ℤ_[2]] Out) (y : ∀ i, W.Flag (Res ℤ_[2] B (S.n i))) : Prop where
  state {x' s a b} : S.Fit x' s a b → (W.generic I).State (S.avg e y x' s a b)
  rk {x' s a b} : S.Fit x' s a b →
    (W.generic I).rk (S.avg e y x' s a b) (fun _ => .id _) = (S.k + 1) * (W.generic I).rk y fun _ => .id _
  light {x' s a b} : S.Fit x' s a b → W.Light (S.avg e y x' s a b) fun i => s i * I.U i
  regular : S.X.Regular 3 (S.marks e y)
  neutral : (∀ i, W.height (y i) = 0) → ∀ i u z, W.height (S.marks e y i u z) = 0
  lipschitz : ∃ C, ∀ s s' : I → ℝ, (∀ i, 0 < s i) → (∀ i, 0 < s' i) → ∀ᶠ i in I.𝒰,
    dist (S.avg e y (fun i => S.x i) s 1 1 i) (S.avg e y (fun i => S.x i) s' 1 1 i) ≤
      C * |Real.log (s i / s' i)| * √(I.U i)
  dil_eq {x' s a b} {u : ℝ} : S.Fit x' s a b → 0 < u → (W.generic I).Same (S.avg e (fun i => ((u : ℝ) • y i)) x' s a b)
    fun i => ((u : ℝ) • S.avg e y x' (fun i => u * s i) a b i)
  into {x' s a b} (l) : S.Fit x' s a b → W.Light y s →
    (W.generic I).Mor y (S.avg e y x' s a b) fun i => S.dir e i (S.unit l)
  out {x' s a b} {Δ : I → ℝ} {Y : I → Type} [∀ i, AddCommGroup (Y i)] {T : ∀ i, W.Flag (Y i)}
      {f : ∀ i, Res ℤ_[2] Out (S.n i) →+ Y i} : S.Fit x' s a b → (W.generic I).State T → W.Light T s →
    (∀ᶠ i in I.𝒰, s i * I.U i ^ 3 / x' i ≤ Δ i) →
    (∀ᶠ ω in I.nearly fun i => windowLaw W (x' i), S.Over (fun i => S.X.lab (ω i)) →
      (∀ l, (W.fibre I ω Δ).Mor y T fun i => (f i).comp (S.dir e i (S.unit l))) ∧ (W.fibre I ω Δ).Mor y T
        fun i => (f i).comp (S.dir e i (S.vec i (W.char (ω i) / x' i) (a i * S.X.lab (ω i) * b i)))) →
    (W.generic I).Mor (S.avg e y x' s a b) T f
  frame {x' s a b a' b'} {y' : ∀ i, W.Flag (Res ℤ_[2] B (S.n i))} {σ C : ℝ} {c : I → ℤ} {Θ₂ : I → m.O →ₗ[ℤ_[2]] m.O}
      {Θ : I → Matrix (Fin S.k) (Fin S.k) ℝ} {N : I → Matrix (Fin S.k) (Fin S.k) ℤ} :
    S.Fit x' s a b → S.Fit x' s a' b' → (W.generic I).State y' → 0 ≤ σ →
    (∀ z : I → ℤ, I.SizeLE (fun i => z i) σ → (W.generic I).Mor y y' fun i => z i • .id _) → I.SizeLE (fun i => c i) σ →
    (∀ᶠ i in I.𝒰, ∀ l l', |Θ i l l'| ≤ C ∧ S.M i * |N i l l' - c i * Θ i l l'| ≤ C * |(c i : ℝ)|) →
    (∀ᶠ i in I.𝒰, ∀ g ∈ m.V.G, ((a i).2 * g * (b i).2 ∈ m.V.frame ↔ (a' i).2 * g * (b' i).2 ∈ m.V.frame) ∧
      Θ₂ i (m.V.ρ ((a i).2 * g * (b i).2)) = m.V.ρ ((a' i).2 * g * (b' i).2)) →
    (∀ᶠ i in I.𝒰, ∀ g ∈ S.F.H,
      (Θ i).mulVec (S.flat (S.F.π ((a i).1 * g * (b i).1))) = S.flat (S.F.π ((a' i).1 * g * (b' i).1))) →
    (W.generic I).Mor (S.avg e y x' s a b) (S.avg e y' x' s a' b')
      fun i => Res.map (S.n i) (e.conj ((S.turn (c i • Θ₂ i) (N i)).rTensor B))
  stretch {x' s a b a' b'} {y' : ∀ i, W.Flag (Res ℤ_[2] B (S.n i))} {σ C : ℝ} {c : I → ℤ} {Θ₂ : I → m.O →ₗ[ℤ_[2]] m.O}
      {Θ : I → Matrix (Fin S.k) (Fin S.k) ℝ} {N : I → Matrix (Fin S.k) (Fin S.k) ℤ} {ν : I → ℝ} :
    (∀ i, 0 < ν i) → Tendsto ν I.𝒰 (𝓝 1) → S.Fit x' s a b → S.Fit x' s a' b' → (W.generic I).State y' → 0 ≤ σ →
    (∀ z : I → ℤ, I.SizeLE (fun i => z i) σ → (W.generic I).Mor y y' fun i => z i • .id _) → I.SizeLE (fun i => c i) σ →
    (∀ᶠ i in I.𝒰, ∀ l l', |Θ i l l'| ≤ C ∧ S.M i * |N i l l' - c i * Θ i l l'| ≤ C * |(c i : ℝ)|) →
    (∀ᶠ i in I.𝒰, ∀ g ∈ m.V.G, ((a i).2 * g * (b i).2 ∈ m.V.frame ↔ (a' i).2 * g * (b' i).2 ∈ m.V.frame) ∧
      Θ₂ i (m.V.ρ ((a i).2 * g * (b i).2)) = m.V.ρ ((a' i).2 * g * (b' i).2)) →
    (∀ᶠ i in I.𝒰, ∀ g ∈ S.F.H,
      (Θ i).mulVec (S.flat (S.F.π ((a i).1 * g * (b i).1))) = (ν i)⁻¹ • S.flat (S.F.π ((a' i).1 * g * (b' i).1))) →
    (W.generic I).Mor (S.avg e y x' s a b) (S.avg e y' (ν * x') (ν * s) a' b')
      fun i => Res.map (S.n i) (e.conj ((S.turn (c i • Θ₂ i) (N i)).rTensor B))

class HasAverages : Prop where
  averages {B Out : Type} [AddCommGroup B] [Module ℤ_[2] B] [Module.Free ℤ_[2] B] [Module.Finite ℤ_[2] B] [AddCommGroup Out]
    [Module ℤ_[2] Out] (e : S.A ⊗[ℤ_[2]] B ≃ₗ[ℤ_[2]] Out) {y} : (W.generic I).State y → S.Averages e y
  adic {s : I → ℝ} (τ : ℝ) : (∀ i, 0 < s i) → (W.generic I).Mor (S.P s τ) (S.RescaledSpreadFlag s τ) S.flags.y₂
  loc {B Out B' Out' : Type} [AddCommGroup B] [Module ℤ_[2] B] [Module.Free ℤ_[2] B] [Module.Finite ℤ_[2] B]
      [AddCommGroup Out] [Module ℤ_[2] Out] [AddCommGroup B'] [Module ℤ_[2] B'] [Module.Free ℤ_[2] B']
      [Module.Finite ℤ_[2] B'] [AddCommGroup Out'] [Module ℤ_[2] Out'] (e : S.A ⊗[ℤ_[2]] B ≃ₗ[ℤ_[2]] Out)
      (e' : S.A ⊗[ℤ_[2]] B' ≃ₗ[ℤ_[2]] Out') {y y'} {s Δ : I → ℝ} : S.X.Local S.K S.p →
    (W.generic I).State y → (W.generic I).State y' → W.Light y (fun i => Δ i / I.U i ^ 10) →
    W.Light y' (fun i => Δ i / I.U i ^ 10) → (∀ i, 0 < s i) → (∀ i, 0 < Δ i) → I.HasSize (s / Δ) (S.a / 2) →
    ∀ᶠ ω in I.nearly fun _ => W.above S.p, ∀ g : I → B →ₗ[ℤ_[2]] B',
      (W.fibre I ω Δ).Mor y y' (fun i => Res.map (S.n i) (g i)) → ∃ (ν : I → ℝ) (b : I → S.X.Γ),
      (∀ i, 1 ≤ ν i) ∧ Tendsto ν I.𝒰 (𝓝 1) ∧ Tendsto b I.𝒰 (𝓝 1) ∧
      (W.fibre I ω 0).Mor (S.avg e y (fun i => ν i * S.x i) (ν * s) 1 b) (S.avg e' y' (fun i => ν i * S.x i) (ν * s) 1 b)
        fun i => Res.map (S.n i) (e'.toLinearMap ∘ₗ (g i).lTensor S.A ∘ₗ e.symm.toLinearMap)

def Adjoint : Prop := ∀ (δ : I → ℝ) (τ : ℕ), (∀ i, 0 < δ i) → τ ≤ 3 * S.top →
  ∀ᶠ ω in I.nearly fun i => windowLaw W (S.x i), S.Over (fun i => S.X.lab (ω i)) →
    let φ := W.fibre I ω fun i => δ i * Real.exp (-S.K * I.U i)
    let f i := Res.map (S.n i) <|
      S.form i (m.d (m.V.ρ (W.frob (ω i)))) fun l => W.char (ω i) * S.flat (S.F.π (S.X.g (ω i))) l
    φ.Mor (S.P δ τ) (S.β (τ + 3 + 2 * S.a)) f ∧ φ.Mor (S.Lo δ τ) (S.β (τ + 3 + 2 * S.a)) f

def HasVector [NoisesExist] : Prop := ∀ (v : Spot) (x : I → m.O) (q : I → ℤ), v.p = S.p → m.Fixed W v x q →
  (∀ᶠ i in I.𝒰, q i ≠ 0) → ∀ᶠ ω in I.nearly fun _ => W.anchored m.V.G v, ∀ δ, S.flags.Constant δ ω →
  ∃ (u : ℕ) (z : I → m.O) (c : I → ℤ) (w : I → Fin S.k → ℤ), (∀ᶠ i in I.𝒰, c i ≠ 0) ∧ I.SizeLE (fun i => c i) 1 ∧
    (∀ l, I.SizeLE (fun i => w i l) 4) ∧ (∀ᶠ i in I.𝒰, m.V.conj (W.frob (ω i)) (z i) = z i) ∧
    (∀ᶠ i in I.𝒰, m.tr (m.d (z i) * z i) - ((c i * (S.p : ℤ) ^ S.j₀ i) ^ 2 * q i : ℤ) ∈ mults ℤ_[2] ℤ_[2] (S.n i)) ∧
    ∀ σ : ℕ, σ + 1 ≤ S.top → (W.fibre I ω 0).Mor (fun i => (((u + 1 : ℝ)⁻¹ : ℝ) • S.β σ i)) (S.P 1 (σ + 1))
      fun i => S.dir S.rid i (z i, fun l => (w i l : ℤ_[2]))

end Setting
end ShtukaTheory.Positive
