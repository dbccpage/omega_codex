import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Phase
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {n p₀ q : ℕ} {ψ : AddChar (Adele k) Circle}
  {T : Finset (Option (Place k))} {v : Option (Place k)} {S : Set (Option (Place k))} {a : G k n} {f Φ : G k n → ℂ}
  {W : Option (Place k) → G k n → ℂ} {𝒲 E : Option (Place k) → Submodule ℂ (G k n → ℂ)}

theorem local_mul (h : IsLocal v f) (ha : a ∈ SubgroupAtPlaces k n S) (hv : v ∉ S) (g) : f (g * a) = f g :=
  h _ _ (by simpa using (Agree.rfl (g := g)).mul (ha v hv))

theorem local_part (h : IsLocal v f) (hv : v ∈ S) (g) : f (part S g) = f g := h _ _ (agree_part hv g)

theorem exists_agree (T : Finset (Option (Place k))) (x : Option (Place k) → G k n) :
    ∃ g ∈ SubgroupAtPlaces k n T, ∀ v ∈ T, Agree g (x v) v := by
  classical
  suffices ∃ g : G k n, ∀ v ∈ T, Agree g (x v) v from
    this.elim fun g h => ⟨part (T : Set (Option (Place k))) g, part_mem_At (T : Set (Option (Place k))) g,
      fun v hv => (agree_part (Finset.mem_coe.2 hv) g).trans (h v hv)⟩
  induction T using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert w T hw ih =>
    obtain ⟨g, h⟩ := ih
    refine ⟨part {w}ᶜ g * part {w} (x w), fun v hv => ?_⟩
    by_cases e : v = w
    · subst e
      simpa using (agree_part_one (S := {v}ᶜ) (w := v) (by simp) g).mul (agree_part (S := {v}) rfl (x v))
    · simpa using ((agree_part (S := {w}ᶜ) e g).trans (h v (by simpa [e] using hv))).mul (agree_part_one (S := {w}) e (x w))

def products (T : Finset (Option (Place k))) (𝒲 : Option (Place k) → Submodule ℂ (G k n → ℂ)) : Submodule ℂ (G k n → ℂ) :=
  Submodule.span ℂ ((fun W => ∏ v ∈ T, W v) '' Set.pi T (𝒲 ·))

def slice (v : Option (Place k)) (g : G k n) : Module.End ℂ (G k n → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun x => part {v}ᶜ g * part {v} x

theorem slice_apply (g x : G k n) : slice v g Φ x = Φ (part {v}ᶜ g * part {v} x) := rfl

open Classical

theorem slice_prod (loc : ∀ v ∈ T, IsLocal v (W v)) (hv : v ∈ T) (g) :
    slice v g (∏ w ∈ T, W w) = (∏ w ∈ T.erase v, W w g) • W v := by
  ext x
  rw [slice_apply, Finset.prod_apply, ← Finset.prod_erase_mul _ _ hv]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w hw => ?_) (loc v hv _ _ ?_)
  · obtain ⟨ne, hw⟩ := Finset.mem_erase.1 hw
    rw [local_mul (loc w hw) (part_mem_At {v} x) ne, local_part (S := {v}ᶜ) (loc w hw) ne]
  · simpa using (agree_part_one (S := {v}ᶜ) (w := v) (by simp) g).mul (agree_part (S := {v}) rfl x)

theorem slice_mem (loc : ∀ v ∈ T, ∀ W ∈ 𝒲 v, IsLocal v W) (h : Φ ∈ products T 𝒲) (hv : v ∈ T) (g) : slice v g Φ ∈ 𝒲 v := by
  refine (Submodule.span_le (p := (𝒲 v).comap (slice v g))).2 ?_ h
  rintro _ ⟨W, hW, rfl⟩
  simpa [slice_prod (fun w hw => loc w hw _ (hW w hw)) hv] using Submodule.smul_mem _ _ (hW v hv)

theorem mem_products_update (loc : ∀ v ∈ T, ∀ W ∈ 𝒲 v, IsLocal v W) (h : Φ ∈ products T 𝒲) (hv : v ∈ T)
    {E : Submodule ℂ (G k n → ℂ)} (sl : ∀ g, slice v g Φ ∈ E) : Φ ∈ products T (Function.update 𝒲 v E) := by
  obtain ⟨P, hP⟩ := LinearMap.exists_extend (LinearMap.id : E →ₗ[ℂ] E)
  let L : Module.End ℂ (G k n → ℂ) := LinearMap.pi fun g => LinearMap.proj g ∘ₗ E.subtype ∘ₗ P ∘ₗ slice v g
  have hL (Φ g) : L Φ g = (P (slice v g Φ)).1 g := rfl
  have : L Φ = Φ := funext fun g => by
    have : P (slice v g Φ) = ⟨_, sl g⟩ := LinearMap.congr_fun hP ⟨_, sl g⟩
    rw [hL, this]
    simpa [slice_apply] using congrArg Φ (part_mul_part_compl {v}ᶜ g)
  rw [← this]
  refine (Submodule.span_le (p := (products T _).comap L)).2 ?_ h
  rintro _ ⟨W, hW, rfl⟩
  refine Submodule.subset_span ⟨Function.update W v (P (W v)), fun w hw => ?_, funext fun g => ?_⟩
  · rcases eq_or_ne w v with rfl | ne
    · simp
    · simpa [ne] using hW w hw
  · simp only [Finset.prod_update_of_mem hv]
    simp [hL, slice_prod (fun w hw => loc w hw _ (hW w hw)) hv, Finset.erase_eq, mul_comm]

theorem mem_products (loc : ∀ v ∈ T, ∀ W ∈ 𝒲 v, IsLocal v W) (h : Φ ∈ products T 𝒲)
    (sl : ∀ v ∈ T, ∀ g, slice v g Φ ∈ E v) : Φ ∈ products T (𝒲 ⊓ E) := by
  have (T' : Finset _) (sub : T' ⊆ T) : Φ ∈ products T (T'.piecewise (𝒲 ⊓ E) 𝒲) := by
    induction T' using Finset.induction_on with
    | empty => simpa using h
    | insert v T' _ ih =>
      obtain ⟨hv, sub⟩ := Finset.insert_subset_iff.1 sub
      rw [Finset.piecewise_insert]
      refine mem_products_update (fun w hw W hW => loc w hw W ?_) (ih sub) hv fun g => ⟨slice_mem loc h hv g, sl v hv g⟩
      exact Finset.piecewise_le_of_le_of_le T' (inf_le_left (b := E)) le_rfl w hW
  refine Submodule.span_mono (Set.image_mono (Set.pi_mono fun v (hv : v ∈ T) => ?_)) (this T le_rfl)
  rw [Finset.piecewise_eq_of_mem _ _ _ hv]

theorem exists_sum_of_mem_products (h : Φ ∈ products T 𝒲) : ∃ (m : ℕ) (c : Fin m → ℂ) (W : Fin m → Option (Place k) → G k n → ℂ),
    (∀ i, ∀ v ∈ T, W i v ∈ 𝒲 v) ∧ Φ = ∑ i, c i • ∏ v ∈ T, W i v := by
  obtain ⟨m, c, x, rfl⟩ := Submodule.mem_span_set'.1 h
  choose W hW e using fun i => (x i).2
  exact ⟨m, c, W, hW, by simp only [← e]⟩

theorem right_mul_rest (loc : ∀ v ∈ T, IsLocal v (W v)) (ha : a ∈ SubgroupAtPlaces k n {v}) :
    right a (f * ∏ w ∈ T.erase v, W w) = right a f * ∏ w ∈ T.erase v, W w := by
  ext g
  simp only [right, Pi.mul_apply, Finset.prod_apply]
  exact congrArg _ (Finset.prod_congr rfl fun w hw =>
    local_mul (loc w (Finset.mem_of_mem_erase hw)) ha (Finset.ne_of_mem_erase hw) g)

theorem eq_zero_of_mul_rest (loc : ∀ v ∈ T, IsLocal v (W v)) (ne : ∀ v ∈ T, W v ≠ 0) (hv : v ∈ T) (hf : IsLocal v f)
    (h : Set.EqOn 0 (f * ∏ w ∈ T.erase v, W w) (atPlaces n T)) : f = 0 := by
  choose! x hx using fun v hv => Function.ne_iff.1 (ne v hv)
  ext y
  obtain ⟨g, hg, ag⟩ := exists_agree T (Function.update x v y)
  have := (h hg).symm
  simp only [Pi.mul_apply, Finset.prod_apply, Pi.zero_apply, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_erase] at this
  obtain e | ⟨w, ⟨ne, hw⟩, e⟩ := this
  · simpa [hf _ _ (ag v hv)] using e
  · exact absurd (by simpa [loc w hw _ _ (ag w hw), ne] using e) (hx w hw)

end AutomorphicGLn.Family.Spectral.Phase
