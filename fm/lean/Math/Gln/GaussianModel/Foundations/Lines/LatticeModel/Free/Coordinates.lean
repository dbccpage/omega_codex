import Gln.GaussianModel.Foundations.Lines.Space.Main

noncomputable section
namespace GaussianFoundations.Lines.Model
open Function Ind
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {Λ J K K' P : Type} {I : Λ → Type} {S T : Set Λ}

theorem pull_cross_congr (X : Ind Ω J) (f : P → J) {g : P → K} {g' : P → K'} (h : ∀ p q, g p = g q ↔ g' p = g' q) :
    (X.cross ⊤).pull (fun p => (f p, g p)) = (X.cross ⊤).pull fun p => (f p, g' p) := by
  have key {K : Type} (g : P → K) : (X.cross ⊤).pull (fun p => (f p, g p)) = (X.cross ⊤).pull fun p => (f p, Quotient.mk (Setoid.ker g) p) := by
    have := pull_cross injective_id (Setoid.kerLift_injective g) X ⊤
    rw [pull_id, pull_top] at this
    rw [← this, pull_pull]; rfl
  rw [key g, key g', show Setoid.ker g = Setoid.ker g' from Setoid.ext h]

theorem pull_cross_const (X : Ind Ω J) (k : K) : (X.cross ⊤).pull (·, k) = X := by
  refine SetLike.ext fun z => ?_
  have e := Finsupp.comapDomain_mapDomain (·, k) (Prod.mk_left_injective k) z
  rw [mem_pull, mem_cross]
  refine ⟨fun h => e ▸ h.1 k, fun h => ⟨fun l => ?_, fun _ => Ind.mem_top⟩⟩
  obtain rfl | n := eq_or_ne k l
  · rwa [e]
  · convert zero_mem X; ext a; exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [n])

structure Coords (I : Λ → Type) (S : Set Λ) (J : Type) where
  get : (∀ i, I i) → J
  surjective : Surjective get
  eq_iff {p q} : get p = get q ↔ ∀ i ∈ S, p i = q i

namespace Coords
variable (c : Coords I S J) (d : Coords I T K) (X Y : Ind Ω J)

def lift (X : Ind Ω J) : Ind Ω (∀ i, I i) := (X.cross ⊤).pull fun p => (c.get p, fun i : ↥Sᶜ => p i)

theorem bijective : Bijective fun p => (c.get p, fun i : ↥Sᶜ => p i) := by
  classical
  refine ⟨fun p q e => funext fun i => ?_, fun ⟨a, r⟩ => ?_⟩
  · obtain ⟨a, b⟩ := Prod.ext_iff.1 e
    exact (em (i ∈ S)).elim (c.eq_iff.1 a i) fun h => congrFun b ⟨i, h⟩
  · obtain ⟨q, rfl⟩ := c.surjective a
    exact ⟨fun i => if h : i ∈ S then q i else r ⟨i, h⟩, Prod.ext (c.eq_iff.2 fun i h => by simp [h]) (funext fun i => by simp [show i.1 ∉ S from i.2])⟩

theorem lift_iInf {σ : Sort*} (X : σ → Ind Ω J) : c.lift (⨅ a, X a) = ⨅ a, c.lift (X a) := by simp only [lift, iInf_cross_top, pull_iInf]
theorem lift_iSup {σ : Sort*} (X : σ → Ind Ω J) : c.lift (⨆ a, X a) = ⨆ a, c.lift (X a) := by
  rw [lift, iSup_cross_top]; exact (reindex (Ω := Ω) (.ofBijective _ c.bijective)).map_iSup _

def hom : CompleteLatticeHom (Ind Ω J) (Ind Ω (∀ i, I i)) :=
  ⟨⟨c.lift, fun s => by rw [sInf_image, sInf_eq_iInf]; simp only [lift_iInf]⟩, fun s => by rw [sSup_image, sSup_eq_iSup]; simp only [lift_iSup]⟩

@[simp] theorem lift_top : c.lift (⊤ : Ind Ω J) = ⊤ := TopHomClass.map_top c.hom
@[simp] theorem lift_bot : c.lift (⊥ : Ind Ω J) = ⊥ := BotHomClass.map_bot c.hom
theorem lift_inf : c.lift (X ⊓ Y) = c.lift X ⊓ c.lift Y := InfHomClass.map_inf c.hom X Y
theorem lift_sup : c.lift (X ⊔ Y) = c.lift X ⊔ c.lift Y := SupHomClass.map_sup c.hom X Y
theorem lift_sInf (s : Set (Ind Ω J)) : c.lift (sInf s) = sInf (c.lift '' s) := map_sInf c.hom s
theorem lift_sSup (s : Set (Ind Ω J)) : c.lift (sSup s) = sSup (c.lift '' s) := map_sSup c.hom s
theorem map_lift (φ : Emb Ω Ω') : (c.lift X).map φ = c.lift (X.map φ) := by simp [lift]

theorem pull_lift {s : J → ∀ i, I i} (o : ∀ i, I i) (h : ∀ a, c.get (s a) = a) (k : ∀ a, ∀ i ∉ S, s a i = o i) : (c.lift X).pull s = X := by
  rw [lift, pull_pull]
  refine .trans ?_ (pull_cross_const X fun i : ↥Sᶜ => o i)
  congr 1; exact funext fun a => Prod.ext (h a) (funext fun i => k a i i.2)

theorem lift_pull (e : S = T) {f : K → J} (h : ∀ p, f (d.get p) = c.get p) : d.lift (X.pull f) = c.lift X := by
  subst e
  have := pull_cross (f := f) (d.surjective.forall₂.2 fun p q => by simp [h, eq_iff]) injective_id X (⊤ : Ind Ω (∀ i : ↥Sᶜ, I i))
  rw [pull_id] at this
  simp only [lift, ← this, pull_pull, comp_def, Prod.map, h, id]

theorem exists_rename (d : Coords I S K) : ∃ f : K → J, Surjective f ∧ ∀ p, f (d.get p) = c.get p :=
  have e (p) : c.get (surjInv d.surjective (d.get p)) = c.get p := c.eq_iff.2 (d.eq_iff.1 (surjInv_eq ..))
  ⟨c.get ∘ surjInv d.surjective, c.surjective.forall.2 fun p => ⟨_, e p⟩, e⟩

def prod (h : Disjoint S T) : Coords I (S ∪ T) (J × K) where
  get p := (c.get p, d.get p)
  surjective := by
    classical
    rintro ⟨a, b⟩
    obtain ⟨⟨p, rfl⟩, q, rfl⟩ := And.intro (c.surjective a) (d.surjective b)
    exact ⟨S.piecewise p q, Prod.ext (c.eq_iff.2 fun i m => by simp [m]) (d.eq_iff.2 fun i m => by simp [h.notMem_of_mem_right m])⟩
  eq_iff := by simp [eq_iff, or_imp, forall_and]

theorem lift_cross_top (h : Disjoint S T) : (c.prod d h).lift (X.cross ⊤) = c.lift X := by
  rw [lift, cross_assoc, top_cross_top, pull_pull]
  refine pull_cross_congr X c.get (g := fun p => (d.get p, fun i : ↥(S ∪ T)ᶜ => p i)) fun p q => ?_
  simp only [Prod.mk.injEq, eq_iff, funext_iff, Subtype.forall]
  have := Set.disjoint_left.1 h; grind

theorem lift_top_cross (h : Disjoint S T) (Y : Ind Ω K) : (c.prod d h).lift (cross ⊤ Y) = d.lift Y := by
  rw [← pull_swap_cross, (d.prod c h.symm).lift_pull _ _ (Set.union_comm ..) fun _ => rfl, lift_cross_top]

theorem lift_cross (h : Disjoint S T) (Y : Ind Ω K) : (c.prod d h).lift (X.cross Y) = c.lift X ⊓ d.lift Y := by
  rw [← c.lift_cross_top d X h, ← c.lift_top_cross d h, ← lift_inf, cross_inf_cross, inf_top_eq, top_inf_eq]

theorem lift_cross_sup (h : Disjoint S T) (Y : Ind Ω K) : (c.prod d h).lift (X.cross ⊤ ⊔ cross ⊤ Y) = c.lift X ⊔ d.lift Y := by
  rw [lift_sup, lift_cross_top, lift_top_cross]

variable [∀ i, Nonempty (I i)]

open Classical in
def fill (S : Set Λ) (a : ∀ i : S, I i) (i) : I i := if h : i ∈ S then a ⟨i, h⟩ else Classical.arbitrary _

def std (I : Λ → Type) [∀ i, Nonempty (I i)] (S : Set Λ) : Coords I S (∀ i : S, I i) :=
  ⟨fun p i => p i, fun a => ⟨fill S a, by simp [fill]⟩, by simp [funext_iff]⟩

theorem pull_fill (X : Ind Ω (∀ i : S, I i)) : ((std I S).lift X).pull (fill S) = X :=
  pull_lift _ X (fun _ => Classical.arbitrary _) (by simp [std, fill]) fun _ _ h => by simp [fill, h]

@[simp] theorem lift_le_lift {X Y : Ind Ω J} : c.lift X ≤ c.lift Y ↔ X ≤ Y := by
  refine ⟨fun l => ?_, fun l => OrderHomClass.mono c.hom l⟩
  obtain ⟨f, s, e⟩ := c.exists_rename (std I S)
  rw [← isExcess.eq_zero, ← excess_pull s, isExcess.eq_zero]
  simpa only [← c.lift_pull _ _ rfl e, pull_fill] using pull_mono (fill S) l

end Coords

open Coords
variable [∀ i, Nonempty (I i)] {X : Ind Ω (∀ i, I i)}

def Flat (S : Set Λ) (X : Ind Ω (∀ i, I i)) : Prop := ∃ Y, (std I S).lift Y = X

theorem Coords.flat_iff (c : Coords I S J) : Flat S X ↔ ∃ Y, c.lift Y = X := by
  have key {J K : Type} (c : Coords I S J) (d : Coords I S K) : (∃ Y, c.lift Y = X) → ∃ Y, d.lift Y = X :=
    fun ⟨Y, h⟩ => let ⟨_, _, e⟩ := c.exists_rename d; ⟨_, (c.lift_pull d Y rfl e).trans h⟩
  exact ⟨key _ _, key _ _⟩

theorem flat_univ : Flat .univ X := by
  let c : Coords I .univ (∀ i, I i) := ⟨id, surjective_id, by simp [funext_iff]⟩
  exact c.flat_iff.2 ⟨X, (pull_id _).symm.trans (c.pull_lift X (Classical.arbitrary _) (fun _ => rfl) (by simp))⟩

theorem Flat.mono (h : Flat S X) (l : S ⊆ T) : Flat T X := by
  obtain ⟨Y, rfl⟩ := h
  exact Set.union_sdiff_cancel l ▸ (flat_iff _).2 ⟨_, lift_cross_top _ (std I (T \ S)) Y Set.disjoint_sdiff_right⟩

theorem Flat.inter (h : Flat S X) (k : Flat T X) : Flat (S ∩ T) X := by
  classical
  have d : Disjoint (S ∩ T) (S \ T) := Set.disjoint_sdiff_inter.symm
  obtain ⟨B, e⟩ := ((std I _).prod (std I _) d).flat_iff.1 ((Set.inter_union_sdiff S T).symm ▸ h)
  obtain ⟨A, rfl⟩ := k
  have inj {U V : Set Λ} (l : U ⊆ V) : Injective fun (a : ∀ i : U, I i) (i : V) => fill U a i :=
    fun a b e => funext fun i => by simpa [fill] using congrFun e ⟨i, l i.2⟩
  have := pull_cross (inj (Set.inter_subset_right : S ∩ T ⊆ T)) (inj (Set.sdiff_subset_compl S T)) A ⊤
  refine ⟨A.pull fun a (i : T) => fill (S ∩ T) a i, .trans ?_ e⟩
  rw [← lift_cross_top _ (std I _) _ d]; congr 1
  rw [pull_top] at this
  rw [← this, ← ((std I _).prod (std I _) d).pull_lift B (s := fun a => T.piecewise (fill _ a.1) (fill _ a.2)) fun _ => Classical.arbitrary _]
  · rw [e, lift, pull_pull]; congr 1
    exact funext fun a => Prod.ext (funext fun i => by simp [std]) (funext fun i => by simp [show i.1 ∉ T from i.2])
  · exact fun a => Prod.ext (funext fun i => by simp [prod, std, fill, i.2.1, i.2.2]) (funext fun i => by simp [prod, std, fill, i.2.1, i.2.2])
  · intro a i n
    rw [Set.inter_union_sdiff] at n; simp [Set.piecewise, fill, n]

end GaussianFoundations.Lines.Model
