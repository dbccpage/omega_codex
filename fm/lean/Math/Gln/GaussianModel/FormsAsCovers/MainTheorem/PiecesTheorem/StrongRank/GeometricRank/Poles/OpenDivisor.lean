import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.ConvexDivisorCancellation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Cancel
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over
open Weak (ample isConvex_of_ample)
open Products.Lat (Divides)

variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {a f g o Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (X.E n)}
  {ε : ℝ} {u F F' : P → ℝ} {G : ℕ → P → ℝ} {𝒰 : Submodule ℚ (P → ℝ)}

local notation "Cvx" => Grand.Limit.IsConvex
local notation "𝐡" => Tests.Space.polar H

open Yoneda Yoneda.Sites
variable [NeZero d] {K : Type} [OpField K] [Consts Y.C K] [Serves Y.C K] {E : Y.Sheaf H} {S : Exchange Y.C K} {T : NearSectionPair H S} {L : Flat fun _ => E.M} {N : Sites T A} {n : Deg H → ℕ}
  {R : ∀ a : Deg H, Grand.Limit.IsConvex a.1 → N.Row L (a + o) (n a)}

set_option maxHeartbeats 1600000 in
theorem isOpen_of_hasNarrowDenominator (bed : IsBaseLattice R) (k : IsLoose 𝓑 (Sites.inner R) G) (cZ : Cvx Z.1) (pos : 0 ≤ Z.1) (positive : IsPositive N u) (mem : ∀ j : ℕ, Z.1 ⊓ j • u⁺ ∈ Deg H)
    (fades : HasNarrowDenominator X (Z.1 ⊓ u⁺) G) : Sites.IsOpen Z R := by
  refine ⟨cZ, pos, fun c m a p => ?_⟩
  let C := (Sites.inner R).bare N.splits c m
  suffices key : C.dim (a + Z) ≤ Mx.rk (C.act a (a + Z) 1) from ⟨(k.dim_le N.splits c m p cZ).trans key, key⟩
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  have band := isBand bed positive
  obtain ⟨⟨θ, θ0, x₁⟩, ⟨j, g, j0, eg, kills⟩, v, ev, loose⟩ := And.intro (eventually_mem_nhdsWithin.and (k.thick N.splits c m p ε0)).exists (And.intro (band.zeros c m) band.poles)
  obtain ⟨⟨co, o0⟩, second⟩ := loose.nsmul N.splits j
  have big := k.lean.big.smul θ0; have j1 : (1 : ℝ) ≤ j := mod_cast j0
  have am : ample H (θ • 𝐡 + (a + (j • v - g))) := (ample H).add ⟨θ, θ0, by rw [Over.lower, sub_self]; exact .zero⟩ <| p.add <|
    (band.flat.2.const_mul j.cast_nonneg).congr fun x => by simp [ev, eg]; linear_combination (j : ℝ) * posPart_sub_negPart (u x)
  have x₃ := k.dim_le_rank_act_band N.splits c m (f := Z) (g := g) (w := ⟨_, mem j⟩) am ((ample H).add am cZ) pos
    (eg ▸ ⟨nsmul_mem (S := (convex P).Convex) (Limit.Divisors.sup_mem band.flat.1 Limit.IsConvex.zero) j, nsmul_nonneg (posPart_nonneg u) j⟩) kills (by rw [eg])
    fun t t0 => fades.mono (le_inf pos (posPart_nonneg u)) (t * j) fun x => by
      change t * min (Z.1 x) (j • u⁺ x) ≤ t * j * min (Z.1 x) (u⁺ x)
      rw [mul_assoc, mul_min_of_nonneg _ _ j.cast_nonneg, nsmul_eq_mul]; gcongr; exact le_mul_of_one_le_left (pos x) j1
  rw [show θ • 𝐡 + (a + (j • v - g)) + g = a + θ • 𝐡 + j • v by abel] at x₃
  have q : Cvx (a + Z).1 := p.add cZ; have more : Cvx (θ • 𝐡 + j • v).1 := big.convex.add co
  have p₁ : Cvx (a + θ • 𝐡).1 := p.add big.convex; have p₂ : Cvx (a + θ • 𝐡 + j • v).1 := p₁.add co; have p₃ : Cvx (a + θ • 𝐡 + j • v + Z).1 := p₂.add cZ
  have far := Y.all.one (D := (θ • 𝐡 + j • v).1) (add_nonneg big.nonneg o0)
  have x₂ : C.dim _ ≤ Mx.rk (C.act _ _ 1) := (second c m p₁).2; have x₀ := k.dim_le N.splits c m q more
  have y₂ := (C.rk_mul p p₁ (mem_step (u := θ • 𝐡) (Y.all.one big.nonneg) a) p₂ (mem_step (Y.all.one o0) _)).2.2
  have y₃ := (C.rk_mul p p₂ (add_assoc a _ _ ▸ mem_step far a) p₃ (mem_step (Y.all.one pos) _)).2.2
  obtain ⟨y₄, y₅, -⟩ := C.rk_mul (c := a + Z + (θ • 𝐡 + j • v)) p q (mem_step (Y.all.one pos) a) (q.add more) (mem_step far _)
  rw [show a + Z + (θ • 𝐡 + j • v) = a + θ • 𝐡 + j • v + Z by abel] at x₀ y₄ y₅
  rw [mul_one] at y₂ y₃ y₄ y₅
  linarith only [x₀, x₁ 1 (Y.all.one big.nonneg) isUnit_one, x₂, x₃, y₂, y₃, y₄, y₅]

end FormsAsCovers.Summit.Prime.Strong.Cancel
