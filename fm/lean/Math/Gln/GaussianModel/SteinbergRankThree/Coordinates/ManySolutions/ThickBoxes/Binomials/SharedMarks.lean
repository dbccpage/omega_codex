import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.BoundedMaps

namespace SteinbergRankThree.Coordinates.Many.Thick.Binomials
open Filter GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Matrix

variable {σ : Scale} {K : Lin} [Tensor K] [Complete K] {S α : Type} [Finite S] [Finite α] {ι ι' κ κ' : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)]

theorem isCond_fibre {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] {P : S → Cond F ι} (h : ∀ s, IsCond (P s)) (p : S → Prop) :
    IsCond fun x => ∀ s, p s → P s x := by
  simpa using IsCond.all (s := {s | p s}.toFinite.toFinset) fun s _ => h s

theorem portion_le_fibres {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] (𝒜 : Adic σ F K) {P : S → Cond F ι} (h : ∀ s, IsCond (P s))
    (poly : σ.Poly fun i => Fintype.card (ι i)) (mark : S → α) (Y : α → K.Sub Unit) :
    portion 𝒜 P (fun s => Y (mark s)) .univ ≤ portion 𝒜 (fun a x => ∀ s, mark s = a → P s x) Y .univ := by
  by_cases n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)
  swap; · rw [portion_of_empty 𝒜 n]; exact portion_nonneg _
  obtain ⟨R, -, t, o⟩ := exists_chart_off 𝒜 poly n Set.finite_univ Y Set.countable_empty
  suffices solve 𝒜 R P (fun s => Y (mark s)) .univ ≤ solve 𝒜 R (fun a x => ∀ s, mark s = a → P s x) Y .univ by
    have := rk_mono this
    rw [rk_solve 𝒜 Set.finite_univ (fun s _ => h s) fun s _ => o _ trivial, rk_solve 𝒜 Set.finite_univ (fun a _ => isCond_fibre h _) o] at this
    simpa [t] using this
  refine (le_solve 𝒜).2 ⟨inf_le_left, fun a _ => ?_⟩
  suffices ∀ u : Finset S, (∀ s ∈ u, mark s = a) → solve 𝒜 R P (fun s => Y (mark s)) .univ ≤ (𝒜.ker R fun x => ∀ s ∈ u, P s x) ⊔ Y a by
    simpa using this {s | mark s = a}.toFinite.toFinset
  intro u k
  induction u using Finset.cons_induction with
  | empty => rw [𝒜.ker_all R fun s _ => h s]; simp [t]
  | cons s u _ ih =>
    have i (Q) : Indep (𝒜.ker R Q) (Y a) := On.indep_compl (𝒜.on_ker R _) (o _ trivial)
    have e := inf_sup_pow (i (P s)) (i fun x => ∀ s ∈ u, P s x)
    simp only [Lin.Sub.pow_unit, Finset.forall_mem_cons] at e k ⊢
    rw [𝒜.ker_and R (h s) (.all fun s _ => h s)]
    first | rw [e] | rw [← e]
    exact le_inf (k.1 ▸ ((le_solve 𝒜).1 le_rfl).2 s trivial) (ih k.2)

variable {F E : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [NormedField E] [IsUltrametricDist E] (φ : F →+* E) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
include hφ

theorem isCond_map {b : ∀ i, Matrix (κ i) (ι i) E} (h : Adic.Bounded b) : IsCond fun x => Kills b fun i u => φ (x i u) := by
  let := φ.toAlgebra
  let : NormedSpace F E := ⟨fun a b => hφ a ▸ (norm_mul (φ a) b).le⟩
  have e (x : ∀ i, ι i → F) (i r) : Fintype.linearCombination F (b i r) (x i) = (b i *ᵥ fun u => φ (x i u)) r :=
    Finset.sum_congr rfl fun u _ => mul_comm (φ (x i u)) _
  have := isCond_null_family (E := F) fun i r => Fintype.linearCombination F (b i r)
  simp only [e] at this
  exact this fun x m => h.moderate (by simpa only [Moderate, hφ] using m)

theorem portion_le_mul_portion_of_shared_mark [Datum] (𝒜 : Adic σ F K) {d : σ → ℕ} {p q : ℝ} (hp : HasSize ι d p) (hq : HasSize ι' d q) {b : Tests S κ ι E} {b' : Tests α κ' ι' E}
    (hb : ∀ s, Adic.Bounded (b s)) (hb' : ∀ a, Adic.Bounded (b' a)) (mark : S → α) (Y : α → K.Sub Unit) (T : ∀ i, Matrix (ι' i) (ι i) E)
    (mem : ∀ i u v, ∃ x, φ x = T i u v) (hT : Adic.Bounded T) (inj : ∀ x, Kills T x → Adic.Null x)
    (pres : ∀ a x, (∀ s, mark s = a → Kills (b s) x) → Kills (b' a) fun i => T i *ᵥ x i) :
    p * portion 𝒜 (fun s x => Kills (b s) fun i u => φ (x i u)) (fun s => Y (mark s)) .univ ≤
      q * portion 𝒜 (fun a x => Kills (b' a) fun i u => φ (x i u)) Y .univ := by
  have c (s) := isCond_map φ hφ (hb s)
  choose U hU using mem
  have e (i x) : (fun u => φ (mulVecLin (of (U i)) x u)) = T i *ᵥ fun u => φ (x u) := by ext; simp [hU, mulVec, dotProduct]
  have bU : Adic.Bounded fun i => of (U i) := by simpa only [Adic.Bounded, of_apply, ← hφ, hU] using hT
  refine (mul_le_mul_of_nonneg_left (portion_le_fibres 𝒜 c hp.poly mark Y) hp.nonneg).trans ?_
  refine portion_le_of_injective 𝒜 hp hq Set.finite_univ (fun a _ => isCond_fibre c _) (fun a _ => isCond_map φ hφ (hb' a)) (fun i => mulVecLin (of (U i)))
    (fun _ m => bU.moderate m) (fun x _ n => ?_) fun a _ x _ k => ?_
  · simpa only [Adic.Null, hφ] using inj (fun i u => φ (x i u)) (by simpa only [Kills, ← e, Adic.Null, hφ] using n)
  · exact (congrArg (Kills (b' a)) (funext fun i => e i (x i))).mpr (pres a _ k)

end SteinbergRankThree.Coordinates.Many.Thick.Binomials
