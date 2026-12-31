import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.ModuleLength.Defs
import Mathlib.Tactic.LinearCombination
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts.Diagonal
open Function Fintype
variable {S M Y ι : Type} [Ring S] [AddCommGroup M] [Module S M] [DecidableEq ι] {N : ι → Submodule S (Y → M)} {Φ : (ι → Y) → M}

def tensor (N : ι → Submodule S (Y → M)) (s : Finset ι) : Submodule S ((ι → Y) → M) := ⨅ i ∈ s, ⨅ x, (N i).comap (.funLeft S M (update x i))

theorem mem_tensor {s} : Φ ∈ tensor N s ↔ ∀ i ∈ s, ∀ x, (fun y => Φ (update x i y)) ∈ N i := by
  simp only [tensor, Submodule.mem_iInf]; rfl

variable [Fintype ι] {I α : ι → Type} {p : ∀ i, I i → Y} (info : ∀ i, ∀ φ ∈ N i, (∀ a, φ (p i a) = 0) → φ = 0)
include info

theorem tensor_eq_zero (Φ) (m : Φ ∈ tensor N .univ) (z : LinearMap.funLeft S M (Pi.map p) Φ = 0) : Φ = 0 := by
  suffices ∀ (s : Finset ι) x, (∀ i ∉ s, ∃ a, p i a = x i) → Φ x = 0 from funext fun x => this .univ x (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro x h
    choose a e using fun i => h i (by simp)
    exact funext e ▸ congrFun z a
  | insert i s _ ih =>
    intro x h
    simpa using congrFun (info i _ (mem_tensor.1 m i (by simp) x) fun a => ih _ fun j n => by
      obtain rfl | e := eq_or_ne j i <;> simp_all) (x i)

variable [HasDim S] [FinMod S M] [∀ i, Fintype (I i)] [∀ i, Fintype (α i)]

theorem realDim_tensor_le : realDim (tensor N .univ) ≤ (∏ i, (card (I i) : ℝ)) * size S M := by
  simpa [realDim_top_fun] using realDim_le_of_injOn (C := ⊤) _ (by simp) (tensor_eq_zero info)

theorem le_realDim_tensor [Nonempty Y] (L : ∀ i, (α i → M) →ₗ[S] Y → M) (inj : ∀ i, Injective (L i)) (sub : ∀ i, N i ≤ LinearMap.range (L i))
    (natural : ∀ i j, i ≠ j → ∀ Ψ : α i → Y → M, (∀ a, Ψ a ∈ N j) → ∀ y, (fun z => L i (Ψ · z) y) ∈ N j)
    (spread : ∀ i j, j ≠ i → ∀ Ψ : Y → Y → M, (∀ z, (Ψ · z) ∈ N i) → (∀ a, Ψ (p i a) ∈ N j) → ∀ y, Ψ y ∈ N j) {G ε : ℝ} (pos : 0 ≤ ε)
    (hα : ∀ i, card (α i) ≤ G) (hI : ∀ i, card (I i) ≤ G) (big : ∀ i, (card (I i) - ε * G) * size S M ≤ realDim (N i)) :
    (∏ i, (card (I i) : ℝ) - card ι * ε * G ^ card ι) * size S M ≤ realDim (tensor N .univ) := by
  suffices ∀ s : Finset ι, ∃ (β : Type) (_ : Fintype β) (E : (β → M) →ₗ[S] (ι → Y) → M), Injective E ∧
      (∀ j ∉ s, ∀ w x y, E w (update x j y) = E w x) ∧ (∀ j ∉ s, ∀ Ψ : β → Y → M, (∀ b, Ψ b ∈ N j) → ∀ x, (fun y => E (Ψ · y) x) ∈ N j) ∧
      card β ≤ G ^ s.card ∧ (∏ i ∈ s, (card (I i) : ℝ) - s.card * ε * G ^ s.card) * size S M ≤ realDim ((tensor N s).comap E) by
    obtain ⟨β, _, E, i, -, -, -, l⟩ := this .univ
    have := FinDim.of_map _ (tensor_eq_zero info)
    grw [← Finset.card_univ, l, realDim_comap_of_injective i, inf_le_right]
  intro s
  induction s using Finset.induction with
  | empty =>
    refine ⟨Unit, inferInstance, .funLeft S M fun _ => (), LinearMap.funLeft_injective_of_surjective _ _ _ fun _ => by simp, by simp,
      fun _ _ _ m _ => m (), by simp, by simp [tensor, realDim_top_fun]⟩
  | insert i s n ih =>
    obtain ⟨β, _, E, inj', free, nat, hβ, l⟩ := ih
    let D : (β × α i → M) →ₗ[S] β → Y → M := .pi fun b => L i ∘ₗ .funLeft S M (b, ·)
    let ev (y : Y) : (β → Y → M) →ₗ[S] β → M := .compLeft (.proj y) β
    have injD : Injective D := fun v w e => funext fun k => congrFun (inj i (congrFun e k.1)) k.2
    have hG := (Nat.cast_nonneg _).trans (hα i)
    refine ⟨β × α i, inferInstance, .pi fun x => .proj x ∘ₗ E ∘ₗ ev (x i) ∘ₗ D, fun v w e => injD ?_, fun j h w x y => ?_, fun j h Ψ m x => ?_, ?_, ?_⟩
    · ext b y
      exact congrFun (@inj' (ev y (D v)) (ev y (D w)) (funext fun x => by simpa [free i n] using congrFun e (update x i y))) b
    · simp [free j (by grind), show i ≠ j by grind]
    · exact nat j (by grind) _ (fun b => natural i j (by grind) _ (fun a => m (b, a)) (x i)) x
    · grw [card_prod, Nat.cast_mul, s.card_insert_of_notMem n, pow_succ, hα, hβ]
    let A : Submodule S (β → Y → M) := .pi .univ fun _ => N i
    let B := ⨅ a, ((tensor N s).comap E).comap (ev (p i a))
    refine le_trans ?_ (realDim_mono (A := (A ⊓ B).comap D) fun w m => mem_tensor.2 fun j h x => ?_)
    · have a : A ≤ LinearMap.range D := fun Ψ m => by
        choose w e using fun b => sub i (m b trivial)
        exact ⟨uncurry w, funext e⟩
      have := FinDim.of_le (sub i)
      have b : excess A B ≤ ∑ _ : I i, excess ⊤ ((tensor N s).comap E) := (excess_iInf_le _ _).trans
        (Finset.sum_le_sum fun a _ => (excess_comap _ _ _).trans_le (excess_mono le_top le_rfl))
      rw [realDim_comap_of_injective injD, inf_of_le_right (inf_le_left.trans a), s.card_insert_of_notMem n, s.prod_insert n]
      rw [excess_eq, excess_of_ge le_top, realDim_top_fun, realDim_pi] at b
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card] at b
      have r : 0 ≤ size S M := realDim_nonneg _
      push_cast
      linear_combination b + (card (I i) : ℝ) * l + (card β : ℝ) * big i + ε * G * size S M * hβ + s.card * ε * G ^ s.card * size S M * hI i
    have k := nat i n (D w) fun b => m.1 b trivial
    show (fun y => E (D w · (update x j y i)) (update x j y)) ∈ N j
    obtain rfl | e := eq_or_ne j i
    · simpa [free j n] using k x
    simpa [e.symm] using spread i j e (fun y z => E (D w · y) (update x j z)) (fun _ => k _)
      (fun a => mem_tensor.1 ((Submodule.mem_iInf _).1 m.2 a) j (by grind) x) (x i)
