import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.Rescaling

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Half

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] {P J : Type} [Leaf P] [Finite J] {𝕜 : Coef} {Z : P → Hs}

theorem exists_formula_count {ζ : J → P → Fin 3 → Cl} (hZ : IsFn 𝕜 Z) (hζ : ∀ j, IsFn 𝕜 (ζ j)) {w : ℝ} (hw : 0 < w) {A : J → Addr → ℝ}
    (hA : ∀ j, IsThickness (A j)) (Y : J → K.Sub Unit) : ∃ F : Formula Unit P K, ∃ c > 0, ∀ (x : P), ∀ 𝕜' ≥ 𝕜, 𝕜'.Has x →
      count (adic K 𝕜') (lower 𝕜' (Z x).vec) w (.range fun j => ⟨lower 𝕜' (ζ j x), A j, Y j⟩) = w ^ 3 - c * (1 - rk (F.value x)) := by
  classical
  have := Fintype.ofFinite J
  let S : System P J := ⟨w, hw, A, hA, 𝕜, Z, hZ, ζ, hζ⟩
  choose T t o using fun j => GaussianFoundations.exists_on (Y j)
  obtain ⟨R, d, one⟩ := S.exists_chart K (Set.countable_iUnion t)
  replace o (j) : On (↑R.sites)ᶜ (Y j) := On.mono (o j) ((Set.subset_iUnion T j).trans d.subset_compl_right)
  have g : (S.problem R).Gives (S.solutions R id Y) := .finsetInf fun j _ => .preimage (.graph (p := S.problem R) j) (.const (o j))
  obtain ⟨F, -, e⟩ := g.exists_formula one
  refine ⟨F, S.total, S.total_pos, fun x 𝕜' l h => ?_⟩
  rw [e]
  exact S.count_eq id (ζ := fun j => lower 𝕜' (ζ j x)) one (fun j => by simp [S, lower, (((Hs.isFn_vec j).comp hZ).mono l).apply_mem h])
    (fun a j => by simp [S, lower, (((isFn_apply j).comp (hζ a)).mono l).apply_mem h]) o

variable [IsRich K] (p : Pattern K)

theorem Pattern.isSlow_value {ζ : P → Fin 3 → Cl} (hZ : IsFn 𝕜 Z) (hζ : IsFn 𝕜 ζ) : IsSlow fun x => p.value (Z x) (ζ x) := by
  intro T t ρ ε pos
  obtain ⟨_, _, -, h⟩ := p.exists_formulas hZ hζ ρ pos p.in_top
  obtain ⟨F, d, -, -, l, -⟩ := h 0 T t
  exact ⟨F, d, by simpa using l⟩

theorem Pattern.isSlow : IsSlow fun y : Hs × (Fin 3 → Cl) => p.value y.1 y.2 := p.isSlow_value (𝕜 := ⊥) isFn_fst isFn_snd

theorem Pattern.isSlow_coord (g) : IsSlow (p.coord g) := (p.translate g).isSlow_value (𝕜 := ⊥) isFn_id (isFn_pi fun _ => isFn_zero)

theorem Pattern.isSlow_slice (z : Hs) {ζ : P → Fin 3 → Cl} (hζ : IsFn 𝕜 ζ) : IsSlow fun x => p.value z (ζ x) :=
  let ⟨_, h, l⟩ := ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜)).exists; p.isSlow_value (isFn_point h) (hζ.mono l)

end SteinbergRankThree.Coordinates
