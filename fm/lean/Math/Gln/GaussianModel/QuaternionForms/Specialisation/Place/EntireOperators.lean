import Gln.GaussianModel.QuaternionForms.Specialisation.Place.PoleRank

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Special.Place
open scoped Special

variable {L L' E E' : Type} [CField L] [CField L'] [OpField E] [OpField E'] {a b p q : L} {R : CSubring L}

namespace Special

variable (z : Special L E)

theorem ext_of_resolves {z z' : Special L E} (h : R.Resolves) (l : R ≤ z.finite) (e : ∀ a ∈ R, z a = z' a) : z = z' := by
  have l' : R ≤ z'.finite := fun a m => by rw [mem_iff, ← e a m, ← e _ (by member), ← mem_iff]; exact l m
  ext a
  obtain ⟨γ, m, ρ, n, r⟩ := h a
  replace m := R.const_mem m
  have k := mem_iff_resolvent z (l m) (l n) r
  have k' := mem_iff_resolvent z' (l' m) (l' n) r
  rw [← e ρ n] at k'
  by_cases u : IsUnit (z ρ)
  · have := (map_eq_one z (sub_mem (k.2 u) (l m)) (l n) r).trans (map_eq_one z' (sub_mem (k'.2 u) (l' m)) (l' n) r).symm
    rwa [← e ρ n, u.mul_left_inj, z.map_sub (k.2 u) (l m), z'.map_sub (k'.2 u) (l' m), e γ m, sub_left_inj] at this
  · rw [z.junk (mt k.1 u), z'.junk (mt k'.1 u)]

theorem Place.isUnit_sub {γ : Const L} (h : IsGeneric (Const.incl L).toNHom {a} γ) : IsUnit (a - γ) := by
  obtain ⟨y, e⟩ := (h.of_hull (B := {a, -1}) (pair_subset (subset_swapHull rfl) (neg_mem (one_mem _)))).row.2
  exact .of_mul_eq_one (-y) (by simpa [sub_eq_add_neg, neg_eq_iff_eq_neg] using e.symm)

def ofHom (φ : L →ₒ E) : Special L E where
  finite := ⟨⊤, le_top, by simp⟩
  toFun := φ
  junk := by simp
  map_one := map_one φ
  map_add := by simp
  map_mul := by simp
  map_smul := by simp
  exists_inverse {a} u := ⟨_, trivial, Ring.mul_inverse_cancel a (by simpa [isUnit_iff_rank] using u)⟩
  resolves a := let ⟨γ, h⟩ := (CField.serves L).exists_generic (countable_singleton a); ⟨γ, γ.mem, _, trivial, Ring.mul_inverse_cancel _ (isUnit_sub h)⟩

@[simp] theorem mem_ofHom (φ : L →ₒ E) : a ∈ (ofHom φ).finite := trivial
@[simp] theorem ofHom_apply (φ : L →ₒ E) : ofHom φ a = φ a := (rfl)

def map (z : Special L E) (ψ : E →ₒ E') : Special L E' where
  finite := z.finite
  toFun a := ψ (z a)
  junk n := by simp [z.junk n]
  map_one := by simp
  map_add h k := by simp [z.map_add h k]
  map_mul h k := by simp [z.map_mul h k]
  map_smul := by simp
  exists_inverse u := z.exists_inverse (by simpa [isUnit_iff_rank] using u)
  resolves := z.resolves

@[simp] theorem finite_map (ψ : E →ₒ E') : (z.map ψ).finite = z.finite := (rfl)
@[simp] theorem map_apply (ψ : E →ₒ E') : z.map ψ a = ψ (z a) := (rfl)
@[simp] theorem pol_map (ψ : E →ₒ E') : (z.map ψ).pol a = z.pol a := (rfl)

theorem Place.vanishes_iff : z.Vanishes a ↔ a ∈ z.finite ∧ z a = 0 := ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

@[simp] theorem vanishes_map (ψ : E →ₒ E') : (z.map ψ).Vanishes a ↔ z.Vanishes a := by simp [vanishes_iff, map_eq_zero_iff ψ ψ.injective]
@[simp] theorem type_map₂ (ψ : E →ₒ E') : (z.map ψ).tp = z.tp := by ext; simp

theorem Place.exists_generic_resolvent (φ : L' →ₒ L) (c : ∀ c ∈ consts L', φ c ∈ z.finite) {a : L'} {γ : Const L'}
    (h : IsGeneric (Const.incl L').toNHom {a} γ) : φ (Ring.inverse (a - γ)) ∈ z.finite := by
  obtain ⟨j, hj⟩ : ∃ j : Const L' →ᵣ z.finite.Ty, ∀ θ, (j θ : L) = φ θ := ⟨z.finite.lift (φ.comp (Const.incl L')).toNHom fun θ => c _ θ.mem, fun _ => rfl⟩
  obtain ⟨δ, ρ, e, e'⟩ := exists_resolvent z.resolves (φ a)
  obtain ⟨p, hp⟩ : ∃ p, p = 1 + δ * ρ := ⟨_, rfl⟩
  rw [← hp] at e
  obtain ⟨x, y, k, l⟩ := h.column_of_swaps ((res z).comp j) (a := res z p) (b := -res z ρ) <| by
    rintro ⟨g, _⟩ ⟨⟨θ, rfl⟩, s⟩
    replace s : j θ * φ a = g • φ a * j θ := by simpa [hj] using congrArg φ (s a rfl)
    have i : (j θ : L) * j ↑θ⁻¹ = 1 := by norm_cast; simp [← map_mul]
    have e₁ : g • φ a * g • (ρ : L) = g • (p : L) := by simp [← e]
    have A : g • ρ = j θ * ρ * (j ↑θ⁻¹ * g • p - δ * j ↑θ⁻¹ * g • ρ) := by
      have : j ↑θ⁻¹ * g • (p : L) = φ a * j ↑θ⁻¹ * g • (ρ : L) := by
        rw [← e₁, ← mul_one (g • φ a), ← i, ← mul_assoc (g • φ a), ← s]; simp [← mul_assoc, mul_eq_one_symm i]
      ext; push_cast at e' ⊢
      rw [this, ← sub_mul, ← sub_mul]; simp only [← mul_assoc]; rw [mul_assoc _ (ρ : L), mul_sub, e']; simp [i]
    generalize j ↑θ⁻¹ * g • p - δ * j ↑θ⁻¹ * g • ρ = u at A
    have B : g • p = j θ * p * u := by
      rw [CSubring.Ty.ext_iff] at A ⊢; push_cast at A ⊢; rw [← e₁, A, ← e]; simp only [← mul_assoc, s]
    exact ⟨res z u, by simpa using congrArg (res z) B, by simpa using congrArg (res z) A⟩
  have u : IsUnit (res z (p - j γ * ρ)) := .of_mul_eq_one_right (x + res z δ * y) <| by
    have := congrArg (res z) hp
    simp only [map_sub, map_add, map_mul, map_one, NHom.comp_apply] at k l this ⊢
    linear_combination (norm := noncomm_ring) this - k - res z δ * l
  obtain ⟨b, m, i⟩ := z.exists_inverse (a := (p - j γ * ρ : z.finite.Ty)) u
  rw [left_inv_eq_right_inv (a := φ (a - γ)) (b := φ (Ring.inverse (a - γ))) (c := ρ * b)
    (by rw [← map_mul, Ring.inverse_mul_cancel _ (isUnit_sub h), map_one]) (by simpa [← e, hj, sub_mul, mul_assoc] using i)]
  member

def comp (z : Special L E) (φ : L' →ₒ L) (h : ∀ c ∈ consts L', φ c ∈ z.finite) : Special L' E where
  finite := ⟨z.finite.toSubring.comap φ.toRingHom, h, by simp⟩
  toFun a := z (φ a)
  junk := z.junk
  map_one := by simp
  map_add h k := by simpa using z.map_add h k
  map_mul h k := by simpa using z.map_mul h k
  map_smul := by simp
  exists_inverse {a} u := by
    obtain ⟨-, u, m⟩ := z.isUnit_iff.1 u
    have e := Ring.mul_inverse_cancel a (by simpa [isUnit_iff_rank] using u)
    exact ⟨_, by rwa [inverse_eq (b := φ (Ring.inverse a)) (by rw [← map_mul, e, map_one])] at m, e⟩
  resolves a := let ⟨γ, k⟩ := (CField.serves L').exists_generic (countable_singleton a)
    ⟨γ, γ.mem, _, exists_generic_resolvent z φ h k, Ring.mul_inverse_cancel _ (isUnit_sub k)⟩

@[simp] theorem mem_comp {φ : L' →ₒ L} {h a} : a ∈ (z.comp φ h).finite ↔ φ a ∈ z.finite := .rfl
@[simp] theorem comp_apply {φ : L' →ₒ L} {h a} : z.comp φ h a = z (φ a) := (rfl)

@[simp] theorem pol_comp {φ : L' →ₒ L} {h a} : (z.comp φ h).pol a = z.pol (φ a) := by
  obtain ⟨γ, m, ρ, n, e⟩ := (z.comp φ h).resolves a
  rw [pol_resolvent (z.comp φ h) (h γ m) n e, pol_resolvent z (ρ := φ ρ) (h γ m) n (by simpa using congrArg φ e), comp_apply]

@[simp] theorem vanishes_comp {φ : L' →ₒ L} {h a} : (z.comp φ h).Vanishes a ↔ z.Vanishes (φ a) := by simp [vanishes_iff]

attribute [irreducible] ofHom map comp

end Special

theorem isClosed_entire : IsClosed (entire L : Set L) :=
  closure_subset_iff_isClosed.1 fun _ m _ _ z => closure_minimal z.entire_le z.isClosed_finite m

theorem IsGeneric.resolvent {γ : Const L} (h : IsGeneric (Const.incl L).toNHom {a} γ) : ∃ ρ ∈ entire L, (a - γ) * ρ = 1 :=
  ⟨_, fun _ _ z => exists_generic_resolvent z (.id L) (fun _ => z.finite.const_mem) h, Ring.mul_inverse_cancel _ (isUnit_sub h)⟩

variable (L) in
theorem resolves_entire : (entire L).Resolves := fun a =>
  let ⟨γ, h⟩ := (CField.serves L).exists_generic (countable_singleton a); ⟨γ, γ.mem, h.resolvent⟩

theorem CSubring.Resolves.entire_le (h : R.Resolves) (u : ∀ q : R.Ty, (∀ τ : RankType R.Ty, τ.rank q = 1) → IsUnit q) : entire L ≤ R := fun a f => by
  obtain ⟨γ, m, ρ, n, e⟩ := h a
  lift ρ to R.Ty using n
  obtain ⟨b, i⟩ := IsUnit.exists_right_inv <| u ρ fun τ => by
    obtain ⟨E, _, x, rfl⟩ := τ.exists_eq_type
    simpa [isUnit_iff_rank] using (mem_iff_resolvent (.extend h x) (CSubring.const_mem _ m) (Special.le_extend h x ρ.mem) e).1 (f E _)
  rw [← sub_add_cancel a γ, show a - γ = b from left_inv_eq_right_inv e (mod_cast i)]
  exact add_mem b.mem (R.const_mem m)

theorem map_mem_entire (φ : L →ₒ L') (h : ∀ c ∈ consts L, φ c ∈ consts L') (m : a ∈ entire L) : φ a ∈ entire L' :=
  fun E _ z => z.mem_comp.1 (m E (z.comp φ fun c m => z.finite.const_mem (h c m)))

def Entire.map (φ : L →ₒ L') (h : ∀ c ∈ consts L, φ c ∈ consts L') : Entire L →ᵣ Entire L' :=
  (entire L').lift (φ.toNHom.comp (entire L).incl) fun a => map_mem_entire φ h a.mem

@[simp] theorem Entire.coe_map (φ : L →ₒ L') (h) (a : Entire L) : (Entire.map φ h a : L') = φ a := rfl

theorem Entire.isUnit_iff {q : Entire L} : IsUnit q ↔ ∀ τ : RankType (Entire L), τ.rank q = 1 := by
  refine ⟨fun u τ => ?_, fun h => ?_⟩
  · obtain ⟨E, _, x, rfl⟩ := τ.exists_eq_type; exact isUnit_iff_rank.1 (u.map x)
  have k (E : Type) [OpField E] (z : Special L E) := z.isUnit_iff.1 (isUnit_iff_rank.2 (h z.tp))
  have u := (k L (.ofHom (.id L))).2.1
  exact ⟨⟨q, .mk (Ring.inverse (q : L)) fun E _ z => (k E z).2.2, CSubring.Ty.ext (Ring.mul_inverse_cancel _ u),
    CSubring.Ty.ext (Ring.inverse_mul_cancel _ u)⟩, rfl⟩

namespace Special

variable (z : Special L E)

theorem exists_fraction (h : a ∈ z.finite) : ∃ q ∈ entire L, IsUnit (z q) ∧ a * q ∈ entire L :=
  let ⟨γ, ρ, e, _⟩ := exists_resolvent (resolves_entire L) a
  ⟨ρ, ρ.mem, (mem_iff_resolvent z (z.coe_entire_mem γ) (z.coe_entire_mem ρ) (by simp [sub_mul, e])).1 h, by rw [e]; member⟩

def ofEntire (x : Entire L →ᵣ E) : Special L E := extend (resolves_entire L) x

@[simp] theorem ofEntire_coe (x : Entire L →ᵣ E) (a : Entire L) : ofEntire x a = x a := extend_coe ..
@[simp] theorem hom_ofEntire (x : Entire L →ᵣ E) : (ofEntire x).hom = x := by ext; simp
@[simp] theorem type_ofEntire (x : Entire L →ᵣ E) : (ofEntire x).tp = x.tp := by ext; simp
theorem ext_entire {z z' : Special L E} (e : ∀ a ∈ entire L, z a = z' a) : z = z' := ext_of_resolves (resolves_entire L) z.entire_le e
@[simp] theorem ofEntire_hom : ofEntire z.hom = z := ext_entire fun a m => ofEntire_coe _ (.mk a m)

theorem exists_ringHom {B : Type} [Ring B] (f : Entire L →+* B) (h : ∀ q : Entire L, IsUnit (z q) → IsUnit (f q)) :
    ∃! g : z.finite.Ty →+* B, ∀ a : Entire L, g (.mk (a : L) (z.coe_entire_mem a)) = f a := by
  have r := resolves_entire L
  have (a : z.finite.Ty) : ∃ y, HasValue z.hom f a y :=
    let ⟨q, m, u, n⟩ := z.exists_fraction a.mem
    ⟨_, .mk q m, .mk _ n, u, rfl, Ring.inverse_mul_cancel_right _ _ (h _ u)⟩
  choose g k using this
  have e (a : Entire L) : g (.mk (a : L) (z.coe_entire_mem a)) = f a := (k _).unique r h (hasValue_coe a)
  refine ⟨.mk' ⟨⟨g, (e 1).trans f.map_one⟩, fun a b => (k _).unique r h ((k a).mul r h (k b))⟩ fun a b => (k _).unique r h ((k a).add r h (k b)), e,
    fun g' e' => RingHom.ext fun a => ?_⟩
  obtain ⟨q, p, u, c, d⟩ := k a
  refine (h q u).mul_right_cancel (.trans ?_ d.symm)
  rw [← e', ← e', ← map_mul]; exact congrArg g' (CSubring.Ty.ext c)

theorem exists_map_eq (j : E' →ₒ E) (h : ∀ a ∈ entire L, z a ∈ range j) : ∃ y : Special L E', y.map j = z := by
  choose x e using fun a : Entire L => (h a a.mem : z.hom a ∈ range j)
  replace e (a) : j (x a) = z.hom a := e a
  obtain ⟨y, k⟩ : ∃ y : Entire L →ᵣ E', ∀ a, j (y a) = z a := by
    refine ⟨⟨⟨⟨⟨x, ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩, e⟩ <;> intros <;> apply j.injective <;> simp [e, -hom_apply]
  exact ⟨ofEntire y, ext_entire fun a m => by lift a to Entire L using m; simp [k]⟩

end Special

end QuaternionForms
