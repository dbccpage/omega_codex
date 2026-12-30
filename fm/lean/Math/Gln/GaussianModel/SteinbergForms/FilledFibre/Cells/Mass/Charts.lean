import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.PolydiscModel
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Mass.JetCount

noncomputable section
namespace SteinbergForms.Filling.Cells.Mass
open SteinbergRankThree.Half Set MvPolynomial SteinbergForms.Local
open Filter hiding map
open SteinbergForms.Leaf (toC norm_toC)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (zeta Stage)

variable [SteinbergRankThree.Datum] {S α ι : Type} [Fintype ι] {n k : ℕ} {Y : Set S} {u : α → S → Cl} {P : S → Set (Leaf.Pt n)} {Z : ι → S × Leaf.Pt n → Cl} {y : S}

theorem fibre_ofLevel {F} (h : F ∈ regular (total Y P) (coords n u k)) (m : y ∈ Y) : (fun z => F (y, z)) ∈ ofLevel k (P y) := by
  obtain ⟨s, h⟩ := Eventually.exists (regular.comp (u := zeta k) (Y := P y) (φ := (y, ·)) h (fun _ o => ⟨m, o⟩) <| by
    rintro (p | a); exacts [regular.gen (u := zeta k) (a := p) fun _ _ => (Leaf.Roots.norm_apply ..).le, regular.const (u a y)])
  refine mem_ofLevel.2 ⟨s.1, .of_near fun ε p => ?_⟩
  obtain ⟨g, i, l⟩ := h.2 ε p
  exact ⟨g, .of_polys (Algebra.adjoin_le (S := Stage.polys n (s.1, k)) (forall_mem_image.2 fun p _ => Stage.entry_mem_polys _ _ (by simp)) i),
    fun z o => (norm_sub_rev ..).trans_le (l z o)⟩

theorem eval₂_mem {R σ : Type} [CommSemiring R] {A : Subalgebra Cl (S → Cl)} (χ : S → R →+* Cl) (v : σ → S → Cl) (a : ∀ r, (χ · r) ∈ A) (b : ∀ j, v j ∈ A)
    (G : MvPolynomial σ R) : (fun p => eval₂ (χ p) (v · p) G) ∈ A := by
  induction G using MvPolynomial.induction_on with
  | C c => simpa only [eval₂_C] using a c
  | add _ _ a b => simp only [eval₂_add]; exact add_mem a b
  | mul_X _ j a => simp only [eval₂_mul, eval₂_X]; exact mul_mem a (b j)

namespace Model
variable (M : Model Y u P Z k)

theorem mem_regular (m : y ∈ Y) {f} (h : f ∈ ofLevel k (P y)) : f ∈ regular (P y) (M.v y) :=
  let ⟨_, a, b⟩ := ((M.eventually_closed m).and h).exists; regular.of_closed (a f b)

include M in
theorem Z_mem (i) : Z i ∈ ring (coords n u k) := by simpa only [M.W_eq] using M.pull (M.W_mem i)

include M in
theorem fixes (m : y ∈ Y) : ∀ᶠ 𝕜 in atTop, Stage.Fixes (𝕜, k) (· ∈ P y) := by
  filter_upwards [eventually_all.2 fun j => eventually_polys (fibre_mem (M.v_mem j) y), eventually_all.2 fun i => eventually_polys (fibre_mem (M.Z_mem i) y)] with 𝕜 a b τ z w c
  have e {f} (h : f ∈ Stage.polys n (𝕜, k)) : ‖f w‖ = ‖f z‖ := by rw [Stage.polynomials_le_functions _ h c, Leaf.Rigid.norm_gal]
  simp only [M.mem_iff y m, e (a _), e (b _)]

section
variable {c : S → (Leaf.Pt n → Cl) →ₗ[Cl] Cl} {K : ℝ} {s : Coef × Finset α}
  (bd : ∀ y ∈ Y, ∀ f ∈ ofLevel k (P y), ∀ B ≥ 0, (∀ z ∈ P y, ‖f z‖ ≤ B) → ‖c y f‖ ≤ K * B)
  (mon : ∀ d, (fun y => c y fun z => eval (M.v y · z) (monomial d 1)) ∈ closed Y (polysIn u s))

theorem eval_ofLevel (y F) : (fun z => eval (M.v y · z) F) ∈ ofLevel k (P y) := ring_le_ofLevel _ (eval_mem_alg (fun j => fibre_mem (M.v_mem j) y) F)

theorem apply_monomial (c : (Leaf.Pt n → Cl) →ₗ[Cl] Cl) (d r) :
    c (fun z => eval (M.v y · z) (monomial d r)) = r * c fun z => eval (M.v y · z) (monomial d 1) := by
  rw [monomial_eq_smul]; simp only [smul_eval]; exact map_smul c r _

include M in
theorem coeff_mem (r : polysIn u s) : r.1 ∈ closed Y (polysIn u s) :=
  let ⟨_, _, b⟩ := (regular.closed (ring_le_regular M.sat.le (over_le_ring r.2))).1; closed.of_mem r.2 b

include bd mon

theorem along (rad : M.ϱ ∈ s.1) {F} (h : F ∈ closed (total Y P) (polysIn (coords n u k) (s.1, Finset.univ.disjSum s.2))) :
    (fun y => c y fun z => F (y, z)) ∈ closed Y (polysIn u s) := closed.of_near fun ε p => by
  obtain ⟨δ, p, o⟩ := exists_pos_mul_lt p K
  obtain ⟨g, i, l⟩ := h.2 δ p
  obtain ⟨G, e⟩ : ∃ G, ∀ y z, eval (M.v y · z) (map (value u s y) G) = g (y, z) := by
    clear l
    induction i using Algebra.adjoin_induction with
    | mem g m =>
      obtain ⟨p | a, m, rfl⟩ := m
      · obtain ⟨j, e⟩ := M.zeta_eq p
        exact ⟨1 + C (algebraMap s.1.field _ ⟨_, rad⟩) * X j, fun y z => by simp only [map_add, map_one, map_mul, map_C, map_X, eval_C, eval_X]; exact e y z⟩
      · exact ⟨C ⟨u a, Algebra.subset_adjoin ⟨a, by simpa using m, rfl⟩⟩, by simp [coords]⟩
    | algebraMap r => exact ⟨C (algebraMap s.1.field _ r), fun _ _ => by rw [map_C, eval_C]; rfl⟩
    | add _ _ _ _ a b => exact a.elim fun F a => b.elim fun G b => ⟨F + G, fun _ _ => by simp only [map_add, a, b]; rfl⟩
    | mul _ _ _ _ a b => exact a.elim fun F a => b.elim fun G b => ⟨F * G, fun _ _ => by simp only [map_mul, a, b]; rfl⟩
  refine ⟨fun y => c y fun z => eval (M.v y · z) (map (value u s y) G), ?_, fun y m => ?_⟩
  · clear e
    induction G using MvPolynomial.induction_on' with
    | add _ _ a b => exact closed.congr (add_mem a b) fun y _ => by simp only [map_add]; exact (map_add (c y) _ _).symm
    | monomial d r => exact closed.congr (mul_mem (M.coeff_mem r) (mon d)) fun y _ => by rw [map_monomial, M.apply_monomial]; rfl
  rw [← map_sub]
  exact (bd y m _ (sub_mem (M.eval_ofLevel y _) (fibre_ofLevel (regular.of_closed h) m)) δ p.le fun z i => by simpa only [Pi.sub_apply, e] using l (y, z) ⟨m, i⟩).trans o.le

theorem rational (m : y ∈ Y) {𝕜 : Coef} {f} (h : Stage.Analytic (𝕜, k) (P y) f) (cl : f ∈ closed (P y) (polysIn (M.v y) (𝕜, .univ))) (val : ∀ f, value u s y f ∈ 𝕜) :
    c y f ∈ 𝕜 := by
  have near {x : Cl} (h : ∀ ε > 0, ∃ a ∈ 𝕜, ‖a - x‖ ≤ ε) : x ∈ 𝕜 := (isComplete_coef 𝕜).isClosed.closure_subset
    ((mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 (by simpa [dist_eq_norm] using h))
  refine near fun ε p => ?_
  obtain ⟨δ, p, o⟩ := exists_pos_mul_lt p K
  obtain ⟨g, i, l⟩ := cl.2 δ p
  obtain ⟨G, e⟩ := exists_of_polysIn i
  simp only [← e, aeval_def, ← eval_map] at l
  refine ⟨_, ?_, map_sub (c y) _ f ▸ (bd y m _ (sub_mem (M.eval_ofLevel y _) (mem_ofLevel.2 ⟨_, h⟩)) δ p.le l).trans o.le⟩
  clear e l
  induction G using MvPolynomial.induction_on' with
  | add _ _ a b => simp only [map_add]; exact (map_add (c y) _ _).symm ▸ add_mem a b
  | monomial d r =>
    rw [map_monomial, M.apply_monomial]
    exact mul_mem (s := 𝕜) r.2 (near fun ε p => let ⟨g, i, l⟩ := (mon d).2 ε p; ⟨_, val ⟨g, i⟩, l y m⟩)

end

theorem β_mem {s} (G : MvPolynomial M.μ (MvPolynomial ι (polysIn u s))) :
    (fun p => eval (M.v p.1 · p.2) (map (eval₂Hom (value u s p.1) (Z · p)) G)) ∈ ring (coords n u k) := by
  have a := eval₂_mem (A := ring (coords n u k)) (fun p => value u s p.1) Z
    (fun r => ring_comp (φ := Prod.fst) (f := r.1) (over_le_ring r.2) fun a => mem_ring (coords n u k) (.inr a)) M.Z_mem
  have := eval₂_mem (A := ring (coords n u k)) (fun p => eval₂Hom (value u s p.1) (Z · p)) (fun j p => M.v p.1 j p.2) (by simpa only [coe_eval₂Hom] using a) M.v_mem G
  simpa only [eval_map] using this

include M in
theorem charts : Nonempty (Charts Y u P Z k) := by
  obtain ⟨d, D, pr, V⟩ := M.exists_covers
  obtain ⟨s, ν, _, L, K, g, β, poly, J⟩ := pr.exists_jets
  choose G hG using poly
  choose! c lim rate using fun y m => (eventually_value u y s).exists.elim fun 𝕜 val => (J y m).exists_limit (V y m) (𝕜 := 𝕜) fun n a d I => by rw [hG, coeff_map]; exact val _
  have bd (a I y) (m : y ∈ Y) (f) (h : f ∈ ofLevel k (P y)) (B) (p : B ≥ 0) (l : ∀ z ∈ P y, ‖f z‖ ≤ B) : ‖c y a I f‖ ≤ max 1 (K (D 1)) * B := by
    simpa [power] using (J y m).limit_le (V y m) (lim y m) (M.mem_regular m h) (r := 1) one_pos (by simp) p (fun z o _ => l z o) a I
  have mon (a I d) : (fun y => c y a I fun z => eval (M.v y · z) (monomial d 1)) ∈ closed Y (polysIn u s) := closed.of_near fun ε p => by
    obtain ⟨n, o⟩ := ((tendsto_half (L * 1)).eventually_le_const p).exists
    refine ⟨_, M.coeff_mem ((G n a d).coeff I), fun y m => ?_⟩
    have := (rate y m (monomial d 1) 1 (fun x m => eval_power x d ▸ norm_power_le m d) a I n).trans o
    rwa [hG, coeff_map] at this
  have E (y) (m : y ∈ Y) : Expands (P y) (fun i z => Z i (y, z)) k (fun a z => eval (M.v y · z) (map (eval₂Hom (value u s y) (Z · (y, z))) (β a))) (c y) fun ε => max 1 (K (D ε)) :=
    { periodic := fun z o w e => (M.fixes m).exists.elim fun _ h => (h (τ := 1) e).mpr o
      bdd := M.bdd.imp fun _ => .imp_right (· y m)
      Z_mem := fun i => fibre_mem (M.Z_mem i) y
      β_mem := fun a => fibre_mem (M.β_mem (β a)) y
      Z_le := fun i z o => (V y m).le z o i
      β_le := fun a z o => (J y m).int a _ ((V y m).le z o) _ ((V y m).mem z o)
      one_le := fun _ => le_max_left ..
      le := fun h p o q l => (J y m).limit_le (V y m) (lim y m) (M.mem_regular m h) p o q fun z a b => l z ⟨a, b⟩
      tendsto := fun h => (lim y m).tendsto (M.mem_regular m h)
      rest := fun F h p _ o => (J y m).limit_rest (V y m) (lim y m) (M.mem_regular m h) F p o
      shift := fun h => (J y m).limit_shift (V y m) (lim y m) (M.mem_regular m h) fun i => M.mem_regular m (ring_le_ofLevel _ (fibre_mem (M.Z_mem i) y))
      rational := ((M.eventually_closed m).and (eventually_value u y s)).mono fun _ o f h a I => M.rational (c := (c · a I)) (bd a I) (mon a I) m h (o.1 f h) o.2
      fixes := M.fixes m }
  choose! deg _ split using fun y m => (E y m).exists_isSplit
  refine ⟨⟨ν, _, c, _, deg, M.Z_mem, fun a => M.β_mem (β a), split, ?_⟩⟩
  obtain ⟨𝕜, rad⟩ := (Coef.eventually_mem M.ϱ).exists
  filter_upwards [eventually_ge_atTop s, eventually_ge_atTop (𝕜, ∅)] with t l o F h a I
  exact M.along (c := (c · a I)) (bd a I) (fun d => closed.over_mono l (mon a I d)) (o.1 rad) h

end Model
end SteinbergForms.Filling.Cells.Mass
