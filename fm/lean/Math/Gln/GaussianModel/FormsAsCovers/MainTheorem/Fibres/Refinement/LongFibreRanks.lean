import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.BoxRanks

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Filter Topology Finset

attribute [local instance] Abelian.hasFiniteBiproducts

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {x y j z : Axes.Form 𝒜} {M N V W : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)}

theorem IsQuot.swap : IsQuot j M N → IsQuot y N W → IsQuot y M V → IsQuot j V W := by
  rintro ⟨p, a⟩ ⟨q, b⟩ ⟨u, k⟩
  choose z₁ _ e₁ _ using a; choose z₂ _ e₂ _ using b; choose z₃ _ e₃ _ using k
  choose v fac using fun c => (e₃ c).desc' (p.app c ≫ q.app c) (by dsimp only; rw [p.comm_assoc, z₂, comp_zero])
  dsimp only at v fac
  have comm (c d s) : V.act c d s ≫ v d = v c ≫ W.act c d s := by rw [← cancel_epi (u.app c), ← u.comm_assoc, fac, reassoc_of% fac c]; simp
  refine ⟨GrMod.homMk v fun c d s _ => comm c d s, fun c => ?_⟩
  have zero : V.act (c - j.g) c j.x ≫ v c = 0 := zero_of_epi_comp (u.app _) (by rw [← u.comm_assoc, fac, reassoc_of% z₁ c, zero_comp])
  have := epi_of_epi_fac (fac c)
  have e : (ShortComplex.mk _ _ zero).Exact := ShortComplex.exact_of_g_is_cokernel _ <| CokernelCofork.IsColimit.ofπ' (v c) zero fun f z => Classical.choice <| by
    obtain ⟨g, (x : p.app c ≫ g = _)⟩ := (e₁ c).desc' (u.app c ≫ f) (by dsimp only; rw [u.comm_assoc, z, comp_zero])
    obtain ⟨g, (y : q.app c ≫ g = _)⟩ := (e₂ c).desc' g (zero_of_epi_comp (p.app _) (by dsimp only; rw [← p.comm_assoc, x, reassoc_of% z₃ c, zero_comp]))
    exact ⟨g, by rw [← cancel_epi (u.app c), reassoc_of% fac c, y, x]⟩
  exact ⟨zero, this, e, ((exact_iff_len _).1 e).trans (congrArg _ (rank_of_epi (v c)))⟩

variable {α β : Type} [Fintype α] [Fintype β] (a : α → G) (b : β → G) (s : α → β → B)

def corank (V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (g : G) : ℝ := ∑ j, len (V.obj (b j + g)) - mrank (a · + g) (b · + g) s V

theorem corank_le {g h} (f : ∀ c, V.obj (c + g) ⟶ W.obj (c + h)) (comm : ∀ i j, V.act _ _ (s i j) ≫ f (b j) = f (a i) ≫ W.act _ _ (s i j)) :
    corank a b s W h ≤ corank a b s V g + ∑ j, (len (W.obj (b j + h)) - rank (f (b j))) := by
  let m (V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (g) := biproduct.matrix fun i j => V.act (a i + g) (b j + g) (s i j)
  have e : m V g ≫ biproduct.map (f <| b ·) = biproduct.map (f <| a ·) ≫ m W h := biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simp [m, comm]
  have k := rank_sylvester (m V g) (biproduct.map (f <| b ·))
  grw [e, rank_comp_le_right, rank_biproduct_map, len_biproduct] at k
  rw [corank, corank, sum_sub_distrib, mrank, mrank]; linarith

variable {a b s} (mem : ∀ i j, s i j ∈ 𝒜 (b j - a i))
include mem

theorem act_central {g h} (e : g + x.g = h) (i j) : V.act (a i + g) (b j + g) (s i j) ≫ V.act _ (b j + h) x.x = V.act _ (a i + h) x.x ≫ V.act _ _ (s i j) :=
  (V.act_comp (by simpa using mem i j) _ _).trans (.trans (congrArg _ (x.central _)) (V.act_comp (by simpa [← e] using x.mem) _ _).symm)

theorem IsQuot.corank_mem (g) : IsQuot j V W → corank a b s W g ∈ Set.Icc (corank a b s V g - corank a b s V (g - j.g)) (corank a b s V g) := by
  rintro ⟨p, k⟩
  choose _ epi _ sum using k
  refine ⟨?_, by simpa [rank_of_epi] using corank_le a b s (p.app <| · + g) fun _ _ => p.comm ..⟩
  let m (V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (g) := biproduct.matrix fun i j => V.act (a i + g) (b j + g) (s i j)
  let J {α : Type} [Fintype α] (a : α → G) := biproduct.map fun i => V.act (a i + (g - j.g)) (a i + g) j.x
  have e₁ : m V g ≫ biproduct.map (p.app <| b · + g) = biproduct.map (p.app <| a · + g) ≫ m W g := biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun j => by simp [m]
  have e₂ : J a ≫ m V g = m V (g - j.g) ≫ J b := biproduct.hom_ext' _ _ fun i => biproduct.hom_ext _ _ fun l => by
    simpa [m, J] using (act_central (V := V) mem (sub_add_cancel g j.g) i l).symm
  have zero : J b ≫ biproduct.map (p.app <| b · + g) = 0 := biproduct.hom_ext _ _ fun l => by
    have : V.act (b l + (g - j.g)) (b l + g) j.x ≫ p.app _ = 0 := by rw [← add_sub_assoc]; apply_assumption
    simp [J, -GrMod.Hom.comm, this]
  have x := rank_frobenius (J a) (m V g) (biproduct.map (p.app <| b · + g)); have y := rank_sylvester (m V (g - j.g)) (J b)
  rw [reassoc_of% e₂, zero, comp_zero, RamanujanBound.rank_zero, e₁, rank_epi_comp (biproduct.map (p.app <| a · + g)), e₂] at x
  have : rank (J b) = ∑ l, (len (V.obj (b l + g)) - len (W.obj (b l + g))) := (rank_biproduct_map _).trans (sum_congr rfl fun l _ => by rw [sum, ← add_sub_assoc]; ring)
  rw [this, len_biproduct, sum_sub_distrib] at y
  simp only [corank, mrank]; linarith

theorem IsQuot.corank_long {σ ε : ℝ} {g} (q : IsQuot j V W) (deg : x.g = 3 • j.g)
    (gen : ∑ l, (len (W.obj (b l + (g + 4 • j.g))) - rank (W.act (b l + (g + 1 • j.g)) (b l + (g + 4 • j.g)) x.x)) ≤ ε)
    (near : ∀ n ∈ [(1 : ℕ), 3, 4], |corank a b s V (g + n • j.g) - n * σ| ≤ ε) : |corank a b s W (g + 4 • j.g) - σ| ≤ 2 * ε := by
  have low := (q.corank_mem mem (g + 4 • j.g)).1; have mid := (q.corank_mem mem (g + 1 • j.g)).2
  have high := corank_le a b s (fun c => W.act (c + (g + 1 • j.g)) (c + (g + 4 • j.g)) x.x) (act_central mem (by rw [deg]; module))
  rw [show g + 4 • j.g - j.g = g + 3 • j.g by module] at low
  simp only [List.forall_mem_cons, abs_le, Nat.cast_one, Nat.cast_ofNat] at near ⊢
  constructor <;> linarith

theorem IsQuot.mrank_long {σ τ ε : ℝ} {g} (q : IsQuot j V W) (deg : x.g = 3 • j.g)
    (gen : ∑ l, (len (W.obj (b l + (g + 4 • j.g))) - rank (W.act (b l + (g + 1 • j.g)) (b l + (g + 4 • j.g)) x.x)) ≤ ε)
    (near : ∀ n ∈ [(1 : ℕ), 3, 4], |∑ l, len (V.obj (b l + (g + n • j.g))) - n * τ| + |mrank (a · + (g + n • j.g)) (b · + (g + n • j.g)) s V - n * σ| ≤ ε) :
    |mrank (a · + (g + 4 • j.g)) (b · + (g + 4 • j.g)) s W - σ| ≤ 4 * ε := by
  have zero (V : GrMod 𝒜 (GenericFibreTheory.Rational.Spaces R)) (g) : corank a b 0 V g = ∑ l, len (V.obj (b l + g)) := sub_eq_self.2 (RamanujanBound.rank_eq_zero_iff.2
    (biproduct.hom_ext' _ _ fun _ => biproduct.hom_ext _ _ fun _ => by simp [AddMonoidHom.map_zero]))
  have h₁ := q.corank_long (a := a) (s := 0) (σ := τ) (fun _ _ => zero_mem _) deg gen fun n m => zero .. ▸ le_of_add_le_of_nonneg_left (near n m) (abs_nonneg _)
  have h₂ := q.corank_long (σ := τ - σ) mem deg gen fun n m => le_of_eq_of_le (congrArg _ (by unfold corank; ring)) ((abs_sub ..).trans (near n m))
  rw [zero] at h₁; rw [corank] at h₂; rw [abs_le] at h₁ h₂ ⊢; constructor <;> linarith

end FormsAsCovers.Summit.Fibres.Finer
