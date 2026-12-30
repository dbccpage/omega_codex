import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.AutomorphicForms.JointSatoTate.Chebotarev

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function Matrix
open GeneralLinearForms.Unique (Over componentMapKernel)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)

namespace Fixed

theorem commute_closure {X B : Type} [TopologicalSpace X] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] {S : Set (X × B)} {b : B}
    (h : ∀ p ∈ S, Commute p.2 b) : ∀ p ∈ closure S, Commute p.2 b :=
  fun _ hp => closure_minimal (t := {p : X × B | p.2 * b = b * p.2}) (fun p m => (h p m).eq) (isClosed_eq (continuous_snd.mul continuous_const) (continuous_const.mul continuous_snd)) hp

theorem inner {Z A B C : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [T2Space A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B]
    [Group C] [TopologicalSpace C] [T2Space C] (ρ : Z → A) (τ : Z → B) (ρ' : Z → C) (s : A × B →ₜ* C) (e : ∀ w, ρ' w = s (ρ w, τ w)) (N : Set Z) (z : Z)
    (c1 : ∀ w ∈ N, Commute (τ w) (τ z)) (c2 : ∀ w ∈ N, ∀ w' ∈ N, Commute (τ w) (τ w')) (hz : ρ z ∈ closure (ρ '' N)) (y : C) (hy : y ∈ closure (ρ' '' N)) :
    ∃ b ∈ closure (ρ' '' N), (ρ' z)⁻¹ * y * ρ' z = b⁻¹ * y * b := by
  let S := (fun w => (ρ w, τ w)) '' N
  have e1 : ρ '' N = Prod.fst '' S := by rw [Set.image_image]
  have e2 : ρ' '' N = s '' S := by rw [Set.image_image, funext e]
  rw [e1] at hz
  rw [e2] at hy ⊢
  obtain ⟨p, hp, ep⟩ := continuous_fst.isClosedMap.closure_image_subset S hz
  obtain ⟨r, hr, rfl⟩ := s.continuous.isClosedMap.closure_image_subset S hy
  have k1 : Commute r.2 (τ z) := commute_closure (by rintro _ ⟨w, h, rfl⟩; exact c1 w h) r hr
  have k2 : Commute r.2 p.2 := commute_closure (by
    rintro _ ⟨w, h, rfl⟩
    exact (commute_closure (by rintro _ ⟨w', h', rfl⟩; exact c2 w' h' w h) p hp).symm) r hr
  refine ⟨s p, image_closure_subset_closure_image s.continuous ⟨p, hp, rfl⟩, ?_⟩
  have : (ρ z, τ z)⁻¹ * r * (ρ z, τ z) = p⁻¹ * r * p := by
    refine Prod.ext (by rw [← ep]; rfl) ?_
    show (τ z)⁻¹ * r.2 * τ z = p.2⁻¹ * r.2 * p.2
    rw [mul_assoc, mul_assoc, k1.eq, k2.eq, inv_mul_cancel_left, inv_mul_cancel_left]
  have := congrArg s this
  rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv] at this
  rw [e]
  exact this

theorem exists_sum (n m : ℕ) : ∃ s : U n × U m →ₜ* U (n + m), ∀ x, (s x).val = sum x.1.val x.2.val := by
  have mul (A A' : Matrix (Fin n) (Fin n) ℂ) (B B' : Matrix (Fin m) (Fin m) ℂ) : sum (A * A') (B * B') = sum A B * sum A' B' := by
    simp [sum, fromBlocks_multiply]
  have one : sum (1 : Matrix (Fin n) (Fin n) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 := by simp [sum]
  have st (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) : star (sum A B) = sum (star A) (star B) := by
    simp [sum, star_eq_conjTranspose, fromBlocks_conjTranspose]
  exact ⟨⟨MonoidHom.mk' (fun x => ⟨sum x.1.val x.2.val, mem_unitaryGroup_iff'.2 (by rw [st, ← mul, x.1.2.1, x.2.2.1, one])⟩) fun x y => Subtype.ext (mul _ _ _ _),
    Continuous.subtype_mk (((continuous_subtype_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const
      (continuous_subtype_val.comp continuous_snd)).matrix_reindex _ _) _⟩, fun _ => rfl⟩

theorem mem_closure {D : Datum} {k : Fld} [NumberField k] {n : ℕ} {ρ : Rep D k n} {L : IntermediateField k Qb} {q : image ρ →* Gal(L/k)} (F : IsField ρ L q) (y : image ρ) (h : q y = 1) :
    y.val ∈ closure (ρ '' {w | D.gal w = 1}) := by
  let N : Subgroup (Grp D k) := ⟨⟨⟨{w | D.gal w = 1}, fun {a b} ha hb => by
      have ha : D.gal a = 1 := ha
      have hb : D.gal b = 1 := hb
      show D.gal (a.val * b.val) = 1
      rw [map_mul, ha, hb, mul_one]⟩, map_one D.gal⟩, fun {a} ha => by
      have ha : D.gal a = 1 := ha
      show D.gal (a.val⁻¹) = 1
      rw [map_inv, ha, inv_one]⟩
  have le : Subgroup.closure {u : U n | ∃ x t, u.val = mat ρ (x⁻¹ * D.ι t * x)} ≤ N.map ρ.toMonoidHom := by
    refine (Subgroup.closure_le _).2 ?_
    rintro u ⟨x, t, e⟩
    have g : D.gal (x⁻¹ * D.ι t * x) = 1 := by simp [D.ι_gal]
    let z : Grp D k := ⟨x⁻¹ * D.ι t * x, Subgroup.mem_comap.2 (g ▸ Subgroup.one_mem _)⟩
    exact ⟨z, g, Subtype.ext (e.trans (mat_coe ρ z)).symm⟩
  exact closure_mono (s := (Subgroup.closure {u : U n | ∃ x t, u.val = mat ρ (x⁻¹ * D.ι t * x)} : Set (U n))) le ((F.generated y).1 h)

end Fixed

theorem s_fixed (gen : St_generic) (fld : St_field) (fib : St_fibre) : St_fixed := fun D k _ n m ρ τ ρ' L q c γ H I F Γ sm _ fix com χ z a a' hz e => by
  have := (gen k).2.2.2.1.td
  have := compact_unitary
  obtain ⟨s, hs⟩ := Fixed.exists_sum n m
  obtain ⟨L', q', F'⟩ := fld D k I _ ρ'
  obtain ⟨r, j, δ, -, val, -, ⟨-, -, con⟩, qr, -⟩ := fib D k _ ρ' L' q' c γ F' Γ
  have one (w : Grp D k) (h : D.gal w = 1) : D.gal w ∈ H := h ▸ H.one_mem
  have da : δ a.val = 1 := by
    have h : δ a.val ∈ δ '' connectedComponent 1 := ⟨a.val, a.2, rfl⟩
    rw [(map_continuous δ).image_connectedComponent_eq_singleton] at h
    exact (show δ a.val = δ 1 from h).trans (map_one δ)
  have a2 : a.val.val.2 = 1 := (val _).2.symm.trans da
  have ha := Fixed.mem_closure F' (j a.val) (by rw [qr, da, map_one])
  rw [(val _).1] at ha
  have qz : q (toImage ρ z) = 1 := AlgEquiv.ext fun x => Subtype.ext ((F.gal z x).trans (fix _ hz x x.2))
  obtain ⟨b, hb, eb⟩ := Fixed.inner ρ τ ρ' s (fun w => Subtype.ext ((sm w).trans (hs (ρ w, τ w)).symm)) {w | D.gal w = 1} z (fun w h => com w z (one w h) hz)
    (fun w h w' h' => com w w' (one w h) (one w' h')) (Fixed.mem_closure F _ qz) _ ha
  have up : (b, 1) ∈ image (ρ'.prod γ) := by
    refine map_mem_closure (f := fun u : U (n + m) => (u, (1 : AbsGaloisGroupOf k))) (t := Set.range (ρ'.prod γ)) (continuous_id.prodMk continuous_const) hb ?_
    rintro _ ⟨w, g, rfl⟩
    refine ⟨w, Prod.ext rfl (AlgEquiv.ext fun x => ?_)⟩
    obtain ⟨x, rfl⟩ := c.surjective x
    exact (Γ.apply w x).trans (congrArg (fun s : GQ => c (s x)) g)
  let B : Subgroup.connectedComponentOfOne (image (ρ'.prod γ)) := ⟨⟨_, up⟩, con.subset_connectedComponent (Subgroup.one_mem _) (show δ ⟨_, up⟩ = 1 from (val _).2)⟩
  have : a' = B⁻¹ * a * B := by
    refine Subtype.ext (e.trans (Subtype.ext (Prod.ext eb ?_)))
    show (γ z)⁻¹ * a.val.val.2 * γ z = 1⁻¹ * a.val.val.2 * 1
    rw [a2, mul_one, inv_mul_cancel, mul_one, inv_mul_cancel]
  rw [this, map_mul, map_mul, map_inv, mul_comm (χ B)⁻¹, inv_mul_cancel_right]

end MainClauses.ArithmeticGeometry.Name
