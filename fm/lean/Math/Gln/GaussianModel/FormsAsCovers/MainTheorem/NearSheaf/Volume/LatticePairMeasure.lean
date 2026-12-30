import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.ReesLemma
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.DegreeSeries
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.TubeMeasure

noncomputable section
namespace FormsAsCovers.Summit.Near.Volume.Numbers
open Filter Topology FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space NumberField
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair)

variable {P A : Type} [Divisors P] [CommRing A] [Algebra ℝ A] {Ω : Set P} {S : Set Ω} {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N]
  {pr pr' : P → Pair n} (ν : Numbers A (space Ω) S) (G : Grid Ω N pr) (G' : Grid Ω N pr') (W : Ω → ℝ) (c : ℝ) (l l' : ℕ) {v K : Ω → ℝ} {f g f' g' : Lattices n N → ℝ}

def vol : (Ω → ℝ) →ₗ[ℝ] ℝ := ν.deg ∘ₗ .mulRight ℝ (ν.cl ((G.patch l).e ⊓ (G'.patch l').e) ^ (4 * (frank n - 1))) ∘ₗ ν.cl

def mass : (Lattices n N → ℝ) →ₗ[ℝ] (Lattices n N → ℝ) →ₗ[ℝ] ℝ :=
  ((LinearMap.mul ℝ (Ω → ℝ)).compl₁₂ (.funLeft ℝ ℝ (G.K.point (G.net.chart l)) ∘ₗ .mulLeft ℝ (G.net.part l))
    (.mulRight ℝ (W ⊓ c • (G.patch l).e ⊓ c • (G'.patch l').e) ∘ₗ .funLeft ℝ ℝ (G'.K.point (G'.net.chart l')) ∘ₗ .mulLeft ℝ (G'.net.part l'))).compr₂ (ν.vol G G' l l')

theorem vol_eq (d : v ∈ (space Ω).Div) (cK : K ∈ (space Ω).Convex) (h : ∀ p ∈ S, v p ≠ 0 → ((G.patch l).e ⊓ (G'.patch l').e) p = -K p) :
    ν.vol G G' l l' v = ν.deg (ν.cl v * ν.cl K ^ (4 * (frank n - 1))) :=
  (ν.congr_pow d (inf_div (G.patch l).isLabel.div (G'.patch l').isLabel.div) (neg_mem (mem_div cK)) h _).trans (by rw [map_neg, Even.neg_pow ⟨2 * (frank n - 1), by omega⟩])

theorem vol_nonneg (d : v ∈ (space Ω).Div) (b : Below v (G.patch l).e) (b' : Below v (G'.patch l').e) (pos : ∀ p ∈ S, 0 ≤ v p)
    (core : ∀ p ∈ S, v p ≠ 0 → G.value l f p ≠ 0 ∧ G'.value l' f' p ≠ 0) : 0 ≤ ν.vol G G' l l' v := by
  choose V mem cv using exists_concave G.K (G.net.chart l)
  choose V' mem' cv' using exists_concave G'.K (G'.net.chart l')
  have eq : ν.vol G G' l l' (|v| - v) = 0 := by
    obtain ⟨k, e⟩ : ∃ k, 4 * (frank n - 1) = k + 1 := ⟨4 * frank n - 5, by have := (G.patch l).two_le; omega⟩
    rw [vol, e, pow_succ']
    exact ν.apart (sub_mem (abs_div d) d) (inf_div (G.patch l).isLabel.div (G'.patch l').isLabel.div) (fun p m => .inl (sub_eq_zero.2 (abs_of_nonneg (pos p m)))) _
  rw [map_sub, sub_eq_zero] at eq
  by_contra! neg
  obtain ⟨x, u, du, nu, lu, at', neg⟩ := exists_part (G.patch l).isLabel (-ν.vol G G' l l') mem (abs_div d) (abs_nonneg v) (b.mono (by simp)) (by simpa [eq])
  obtain ⟨x', w, dw, nw, lw, at'', neg⟩ := exists_part (G'.patch l').isLabel _ mem' du nu (b'.mono fun p => (abs_of_nonneg (nu p)).trans_le (lu p)) neg
  obtain ⟨⟨K, cK, e⟩, K', cK', e'⟩ := And.intro (cv x) (cv' x')
  have cL := (space Ω).sup_mem cK cK'
  refine (neg_pos.1 neg).not_ge ((ν.nonneg dw (fun p _ => nw p) (pow_mem (ν.cl_nef cL) _)).trans_eq (ν.vol_eq G G' l l' dw cL fun p m ne => ?_).symm)
  have q := (nw p).lt_of_ne' ne
  have k := core p m (abs_pos.1 (q.trans_le ((lw p).trans (lu p))))
  rw [Pi.sup_apply, ← e ⟨G.net.part_core l f k.1, at' p (q.trans_le (lw p))⟩, ← e' ⟨G'.net.part_core l' f' k.2, at'' p q⟩]
  simp [neg_sup]

variable {W c} (dW : W ∈ (space Ω).Div) (nW : 0 ≤ W) (c0 : 0 ≤ c) (s : f ∈ G.K.atlas.smooth) (s' : f' ∈ G'.K.atlas.smooth)
include dW nW c0 s s'

theorem mass_div : letI v := G.value l f * (G'.value l' f' * (W ⊓ c • (G.patch l).e ⊓ c • (G'.patch l').e))
    v ∈ (space Ω).Div ∧ Below v (G.patch l).e ∧ Below v (G'.patch l').e := by
  have nU := le_inf (le_inf nW (smul_nonneg c0 (G.patch l).isLabel.nonneg)) (smul_nonneg c0 (G'.patch l').isLabel.nonneg)
  have x := below_of_le (v := (G.patch l).e) nU c (fun _ => inf_le_left.trans inf_le_right) c0
  have y := below_of_le (v := (G'.patch l').e) nU c (fun _ => inf_le_right) c0
  have x' := (G'.patch l').weigh_below (G'.weight l' f') y x
  have k := And.intro ((G.patch l).isLabel.weigh_div (G.weight l f) ((G'.patch l').isLabel.weigh_div _
    (inf_div (inf_div dW (Submodule.smul_mem _ c (G.patch l).isLabel.div)) (Submodule.smul_mem _ c (G'.patch l').isLabel.div)) y) x')
      (And.intro ((G.patch l).weigh_below (G.weight l f) x' x') ((G.patch l).weigh_below (G.weight l f) x' ((G'.patch l').weigh_below _ y y)))
  rwa [G.weigh_eq l s x', G'.weigh_eq l' s' y] at k

theorem vol_le_mass (d : v ∈ (space Ω).Div) (b : Below v (G.patch l).e) (b' : Below v (G'.patch l').e)
    (le : ∀ p ∈ S, v p ∈ Set.Icc 0 (G.value l f p * (G'.value l' f' p * (W ⊓ c • (G.patch l).e ⊓ c • (G'.patch l').e) p))) :
    ν.vol G G' l l' v ≤ ν.mass G G' W c l l' f f' := by
  have k := mass_div G G' l l' dW nW c0 s s'
  have neg {e} (b : Below v e) : Below (-v) e := b.mono (by simp)
  refine sub_nonneg.1 ((ν.vol_nonneg G G' l l' (f := f) (f' := f') (sub_mem k.1 d) (k.2.1.add (neg b)) (k.2.2.add (neg b')) (fun p m => sub_nonneg.2 (le p m).2)
    fun p m ne => ?_).trans_eq (map_sub ..))
  exact (mul_ne_zero_iff.1 ((le p m).1.trans_lt ((le p m).2.lt_of_ne' (sub_ne_zero.1 ne))).ne').imp_right left_ne_zero_of_mul

theorem mass_nonneg (a : 0 ≤ f) (b : 0 ≤ f') : 0 ≤ ν.mass G G' W c l l' f f' :=
  (map_zero _).symm.trans_le <| ν.vol_le_mass G G' l l' dW nW c0 s s' (zero_mem _) .zero .zero fun p _ => ⟨le_rfl, mul_nonneg (mul_nonneg (part_nonneg ..) (a _))
    (mul_nonneg (mul_nonneg (part_nonneg ..) (b _)) (le_inf (le_inf nW (smul_nonneg c0 (G.patch l).isLabel.nonneg)) (smul_nonneg c0 (G'.patch l').isLabel.nonneg) p))⟩

theorem abs_mass (t : g ∈ G.K.atlas.smooth) (t' : g' ∈ G'.K.atlas.smooth) {a b : ℝ} (x : ∀ z, |f z| ≤ a * g z) (y : ∀ z, |f' z| ≤ b * g' z) :
    |ν.mass G G' W c l l' f f'| ≤ a * b * ν.mass G G' W c l l' g g' := by
  have k (i j : ℝ) (p : |i| = 1) (q : |j| = 1) := ν.mass_nonneg G G' l l' dW nW c0 (add_mem (Subalgebra.smul_mem _ t a) (Subalgebra.smul_mem _ s i))
    (add_mem (Subalgebra.smul_mem _ t' b) (Subalgebra.smul_mem _ s' j)) (fun z => neg_le_iff_add_nonneg'.1 (neg_le_of_abs_le (by simpa [p] using x z)))
    fun z => neg_le_iff_add_nonneg'.1 (neg_le_of_abs_le (by simpa [q] using y z))
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at k
  rw [abs_le]; constructor <;> linarith [k 1 1 abs_one abs_one, k 1 (-1) abs_one (by simp), k (-1) 1 (by simp) abs_one, k (-1) (-1) (by simp) (by simp)]

end FormsAsCovers.Summit.Near.Volume.Numbers
