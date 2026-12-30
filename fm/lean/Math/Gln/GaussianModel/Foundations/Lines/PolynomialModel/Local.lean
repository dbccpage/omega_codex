import Gln.GaussianModel.Foundations.Classes.IntegerMatrices
import Gln.GaussianModel.Foundations.Ultralimits.SiteAction

noncomputable section
namespace GaussianFoundations.Lines.Example
open Module Finset
variable {K : Type} [Field K] {B ι κ : Type} {S T : Finset Site}

theorem finrank_grid {P Q R : Type} [Finite P] [Finite Q] (X : Submodule K (P → K)) (Y : Submodule K (Q → K)) (Z : Submodule K (R → K))
    (e : P × Q ≃ R) (h : ∀ z, z ∈ Z ↔ (∀ q, (fun p => z (e (p, q))) ∈ X) ∧ ∀ p, (fun q => z (e (p, q))) ∈ Y) :
    finrank K Z = finrank K X * finrank K Y := by
  classical
  have := Fintype.ofFinite P
  let b := finBasis K X
  let f : (Fin (finrank K X) → Y) →ₗ[K] R → K :=
    ⟨⟨fun y r => ∑ k, (y k).1 (e.symm r).2 * (b k).1 (e.symm r).1, fun _ _ => by ext; simp [add_mul, sum_add_distrib]⟩,
      fun _ _ => by ext; simp [mul_sum, mul_assoc]⟩
  have col y q : (fun p => f y (e (p, q))) = (b.equivFun.symm fun k => (y k).1 q).1 := by ext; simp [f]
  have inj : Function.Injective f := fun y y' h => funext fun k => Subtype.ext <| funext fun q =>
    congrFun (b.equivFun.symm.injective (Subtype.ext ((col y q).symm.trans (h ▸ col y' q)))) k
  suffices Z = LinearMap.range f by rw [this, LinearMap.finrank_range_of_inj inj, finrank_pi_fintype]; simp
  ext z; rw [h]; constructor
  · rintro ⟨x, y⟩
    choose l hl using fun k => (b.coord k).exists_extend
    refine ⟨fun k => ⟨fun q => l k fun p => z (e (p, q)), ?_⟩, funext <| e.surjective.forall.2 fun ⟨p, q⟩ => ?_⟩
    · convert Y.sum_mem (t := univ) fun p _ => Y.smul_mem (l k fun j => if p = j then 1 else 0) (y p)
      rw [LinearMap.pi_apply_eq_sum_univ]; simp [mul_comm]
    · refine (congrFun (col _ q) p).trans (congrFun (congrArg Subtype.val (b.equivFun.symm_apply_eq (y := ⟨_, x q⟩).2 ?_)) p)
      exact funext fun k => LinearMap.congr_fun (hl k) ⟨_, x q⟩
  · rintro ⟨y, rfl⟩
    refine ⟨fun q => by rw [col]; exact Subtype.prop _, fun p => ?_⟩
    convert Y.sum_mem (t := univ) fun k _ => Y.smul_mem ((b k).1 p) (y k).2
    simp [f, mul_comm]

abbrev Vec (K B ι : Type) := ι → (Site → B) → K

def subst (t : (Site → B) → Site → B) : Vec K B ι →ₗ[K] Vec K B ι := ⟨⟨fun x i η => x i (t η), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem subst_apply (t) (x : Vec K B ι) (i η) : subst t x i η = x i (t η) := rfl
theorem subst_subst (s t) (x : Vec K B ι) : subst s (subst t x) = subst (fun η => t (s η)) x := rfl
theorem app_subst (f : Mat ι κ) (t) (x : Vec K B ι) : f.app (subst t x) = subst t (f.app x) := by ext; simp [Mat.app_pi]

def slice (S : Finset Site) (ω : Site → B) : Vec K B ι →ₗ[K] Vec K B ι := subst (S.piecewise · ω)

@[simp] theorem slice_apply (ω) (x : Vec K B ι) (i η) : slice S ω x i η = x i (S.piecewise η ω) := rfl

def spread (S : Finset Site) : (ι × (S → B) → K) →ₗ[K] Vec K B ι := ⟨⟨fun v i η => v (i, fun s => η s), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem spread_apply (v : ι × (S → B) → K) (i η) : spread S v i η = v (i, fun s => η s) := rfl
theorem slice_spread (ω) (v : ι × (S → B) → K) : slice S ω (spread S v) = spread S v := by ext; simp

theorem slice_mem (ω) (x : Vec K B ι) : slice S ω x ∈ LinearMap.range (spread S) :=
  ⟨fun p => x p.1 (Function.updateFinset ω S p.2), rfl⟩

def Local (S : Finset Site) (X : Submodule K (Vec K B ι)) : Prop := ∀ x, x ∈ X ↔ ∀ ω, slice S ω x ∈ X

variable {X X' : Submodule K (Vec K B ι)} {Y : Submodule K (Vec K B κ)}

namespace Local

theorem mono (h : Local S X) (l : S ⊆ T) : Local T X := fun x => by
  have e ω ω' : slice S ω (slice T ω' x) = slice S (T.piecewise ω ω') x := by
    ext i η; simp only [slice_apply]; congr 1; ext s; grind [Finset.piecewise]
  exact ⟨fun m ω' => (h _).2 fun ω => e .. ▸ (h x).1 m _, fun m => (h x).2 fun ω => by simpa [e, piecewise_same] using (h _).1 (m ω) ω⟩

theorem inf (h : Local S X) (h' : Local S X') : Local S (X ⊓ X') := fun x => ((h x).and (h' x)).trans forall_and.symm

theorem comap (h : Local S Y) (f : Mat ι κ) : Local S (Y.comap (f.linearMap K)) := fun x => by simpa [slice, app_subst] using h (f.app x)

theorem map (h : Local S X) (f : Mat ι κ) : Local S (X.map (f.linearMap K)) := fun y => by
  refine ⟨fun ⟨x, m, e⟩ ω => ⟨_, (h x).1 m ω, e ▸ app_subst ..⟩, fun m => ?_⟩
  choose! s a b using fun y (m : y ∈ X.map (f.linearMap K)) => m
  refine ⟨fun i η => s (slice S η y) i η, (h _).2 fun ω => ?_, ?_⟩
  · convert (h _).1 (a _ (m ω)) ω using 1
    ext; simp [slice]
  · ext k η; simpa [Mat.app_pi, piecewise_same] using congrFun₂ (b _ (m η)) k η

theorem subst (h : Local S X) (e : Equiv.Perm (Site → B)) (c : ∀ η ω, e (S.piecewise η ω) = T.piecewise (e η) (e ω)) :
    Local T (X.comap (subst e)) := fun x => (h _).trans <| by
  rw [e.surjective.forall (p := fun ω => slice T ω x ∈ _)]; simp [slice, subst_subst, c]

end Local

def dim (S : Finset Site) (X : Submodule K (Vec K B ι)) : ℝ := finrank K ↥(X ⊓ LinearMap.range (spread S)) / Nat.card B ^ #S

variable [Finite B] [Nonempty B] [Finite ι] [Finite κ]

omit [Finite B] [Finite ι] in
theorem dim_eq : dim S X = finrank K (X.comap (spread S)) / Nat.card B ^ #S := by
  have i : Function.Injective (spread (K := K) (B := B) (ι := ι) S) := fun v w e => funext fun p => by
    simpa [Function.updateFinset] using congrFun₂ e p.1 (Function.updateFinset (Classical.arbitrary _) S p.2)
  rw [(Submodule.equivMapOfInjective _ i _).finrank_eq, Submodule.map_comap_eq, inf_comm, dim]

theorem dim_top : dim S (⊤ : Submodule K (Vec K B Unit)) = 1 := by
  have := Fintype.ofFinite B
  rw [dim_eq, Submodule.comap_top, finrank_top]; simp

omit [Finite B] [Finite ι] in
theorem dim_subst (e : Equiv.Perm (Site → B)) (c : ∀ η ω, e (S.piecewise η ω) = T.piecewise (e η) (e ω)) (n : #T = #S) :
    dim T (X.comap (subst e)) = dim S X := by
  let f : Vec K B ι ≃ₗ[K] Vec K B ι := .ofLinearMap (subst e) (subst e.symm) (LinearMap.ext fun _ => by ext; simp) (LinearMap.ext fun _ => by ext; simp)
  have r S ω (x : Vec K B ι) : x ∈ LinearMap.range (spread S) ↔ slice S ω x = x :=
    ⟨fun ⟨_, e⟩ => e ▸ slice_spread .., fun e => e ▸ slice_mem ..⟩
  obtain ⟨ω⟩ : Nonempty (Site → B) := inferInstance
  suffices X.comap (subst e) ⊓ LinearMap.range (spread T) = (X ⊓ LinearMap.range (spread S)).comap f.toLinearMap by
    rw [dim, this, (f.ofSubmodule' _).finrank_eq, n, dim]
  ext x; refine and_congr .rfl ((r T (e ω) x).trans (.trans ?_ (r S ω _).symm))
  rw [← f.injective.eq_iff]; simp [f, slice, subst_subst, c]

namespace Local

omit [Finite κ] in
theorem dim_exact (h : Local S X) (f : Mat ι κ) : dim S (X ⊓ LinearMap.ker (f.linearMap K)) + dim S (X.map (f.linearMap K)) = dim S X := by
  have e : X.map (f.linearMap K) ⊓ LinearMap.range (spread S) = (X ⊓ LinearMap.range (spread S)).map (f.linearMap K) := by
    obtain ⟨ω⟩ : Nonempty (Site → B) := inferInstance
    ext y; constructor
    · rintro ⟨⟨x, m, e⟩, v, rfl⟩
      exact ⟨_, ⟨(h x).1 m ω, slice_mem ..⟩, (app_subst ..).trans ((congrArg _ e).trans (slice_spread ..))⟩
    · rintro ⟨_, ⟨m, v, rfl⟩, rfl⟩
      exact ⟨⟨_, m, rfl⟩, fun p => f.app (fun i => v (i, p.2)) p.1, by ext; simp [Mat.app_pi]⟩
  have := ((f.linearMap K).domRestrict (X ⊓ LinearMap.range (spread S))).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at this
  rw [dim, dim, dim, e, inf_right_comm, ← this]; push_cast; ring

theorem dim_lt (h : Local S X) (h' : Local S X') (l : X < X') : dim S X < dim S X' := by
  refine div_lt_div_of_pos_right (Nat.cast_lt.2 (Submodule.finrank_lt_finrank_of_lt ?_)) (pow_pos (Nat.cast_pos.2 Nat.card_pos) _)
  exact (inf_le_inf_right _ l.le).lt_of_not_ge fun g => l.not_ge fun x m => (h x).2 fun ω => (g ⟨(h' x).1 m ω, slice_mem ..⟩).1

omit [Finite B] [Finite ι] in
private theorem spread_iff {U : Finset Site} (h : Local S X) (e : (S → B) → (T → B) → U → B)
    (c : ∀ η ω : Site → B, e (η ·) (ω ·) = fun s : U => S.piecewise η ω s) (z : ι × (U → B) → K) :
    spread U z ∈ X ↔ ∀ b, spread S (fun p => z (p.1, e p.2 b)) ∈ X := by
  have s : Function.Surjective fun (ω : Site → B) (s : T) => ω s := Subtype.val_injective.surjective_comp_right
  rw [h, s.forall]; congr! 2 with ω; ext; simp [c]

omit [Finite B] [Nonempty B] in
private theorem exists_glue (d : Disjoint S T) : ∃ e : (S → B) × (T → B) ≃ (↥(S ∪ T) → B), ∀ η ω : Site → B,
    (e ((η ·), (ω ·)) = fun s : ↥(S ∪ T) => S.piecewise η ω s) ∧ e ((η ·), (ω ·)) = fun s : ↥(S ∪ T) => T.piecewise ω η s := by
  refine ⟨Equiv.piFinsetUnion (fun _ => B) d, fun η ω => ?_⟩
  constructor <;> ext ⟨s, m⟩ <;> obtain k | k := mem_union.1 m
  · simp [Equiv.piFinsetUnion_left _ d k, k]
  · simp [Equiv.piFinsetUnion_right _ d k, disjoint_right.1 d k]
  · simp [Equiv.piFinsetUnion_left _ d k, disjoint_left.1 d k]
  · simp [Equiv.piFinsetUnion_right _ d k, k]

theorem dim_mono (h : Local S X) (l : S ⊆ T) : dim T X = dim S X := by
  obtain ⟨T, d, rfl⟩ : ∃ U, Disjoint S U ∧ S ∪ U = T := ⟨_, disjoint_sdiff, union_sdiff_of_subset l⟩
  obtain ⟨e, c⟩ := exists_glue (B := B) d
  have := Fintype.ofFinite B
  rw [dim_eq, dim_eq, finrank_grid (X.comap (spread S)) ⊤ _ ((Equiv.prodAssoc ..).trans (.prodCongr (.refl _) e)), finrank_top]
  · simp [card_union_of_disjoint d, pow_add]; field_simp
  · intro z; simpa using h.spread_iff (e ⟨·, ·⟩) (fun η ω => (c η ω).1) z

theorem dim_tens {Z : Submodule K (Vec K B (ι × κ))} (h : Local S X) (h' : Local T Y) (d : Disjoint S T)
    (m : ∀ z, z ∈ Z ↔ (∀ k, (fun i => z (i, k)) ∈ X) ∧ ∀ i, (fun k => z (i, k)) ∈ Y) : dim (S ∪ T) Z = dim S X * dim T Y := by
  obtain ⟨e, c⟩ := exists_glue (B := B) d
  rw [dim_eq, dim_eq, dim_eq,
    finrank_grid (X.comap (spread S)) (Y.comap (spread T)) _ ((Equiv.prodProdProdComm ..).trans (.prodCongr (.refl _) e))]
  · simp [card_union_of_disjoint d]; ring
  · intro z; rw [Submodule.mem_comap, m, Prod.forall, Prod.forall]
    exact (forall_congr' fun k => h.spread_iff (e ⟨·, ·⟩) (fun η ω => (c η ω).1) fun p => z ((p.1, k), p.2)).and
      (forall_congr' fun i => h'.spread_iff (fun b a => e (a, b)) (fun ω η => (c η ω).2) fun p => z ((i, p.1), p.2))

end Local
end GaussianFoundations.Lines.Example
