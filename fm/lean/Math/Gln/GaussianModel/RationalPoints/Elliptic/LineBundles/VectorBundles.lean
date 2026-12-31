import Gln.GaussianModel.RationalPoints.Elliptic.Point
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.FibreRanks

noncomputable section
namespace GaussianFoundations.Points
open Module
variable {k : Type} [Field k] [Ground k] {ι κ α X Y Z V : Type} [Finite ι] [Finite κ] [Variety k X] [Variety k Y] [Variety k Z]
  [AddCommGroup V] [Module k V] {E E' : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)}

variable (X) in
structure QuotientVectorBundle where
  {ι : Type}
  [finite : Finite ι]
  {top : X → Submodule k (ι → k)}
  {bot : X → Submodule k (ι → k)}
  top_bundle : Subbundle top
  bot_bundle : Subbundle bot
  le (p) : bot p ≤ top p

attribute [instance] QuotientVectorBundle.finite

namespace QuotientVectorBundle

section
omit [Ground k]
variable (A A' : Submodule k (ι → k)) (B B' : Submodule k (κ → k))

omit [Finite κ] in
theorem finrank_ker_add (f : (ι → k) →ₗ[k] κ → k) : finrank k ↥(A ⊓ LinearMap.ker f) + finrank k (A.map f) = finrank k A := by
  rw [← (f.domRestrict A).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype,
    Submodule.finrank_map_subtype_eq, add_comm]

omit [Finite ι] [Finite κ] in
variable {A A' B B'} in
private theorem mono (h : A ≤ A') (h' : B ≤ B') : tensor A B ≤ tensor A' B' := fun _ m =>
  mem_tensor.2 ⟨fun b => h ((mem_tensor.1 m).1 b), fun a => h' ((mem_tensor.1 m).2 a)⟩

theorem sup_tensor : tensor (A ⊔ A') B = tensor A B ⊔ tensor A' B := by
  refine le_antisymm (tensor_le.2 fun v m w n => ?_) (sup_le (mono le_sup_left le_rfl) (mono le_sup_right le_rfl))
  obtain ⟨a, h, b, h', rfl⟩ := Submodule.mem_sup.1 m
  convert Submodule.add_mem_sup (mul_mem_tensor h n) (mul_mem_tensor h' n); simp [add_mul]

theorem tensor_sup : tensor A (B ⊔ B') = tensor A B ⊔ tensor A B' := by
  refine le_antisymm (tensor_le.2 fun v n w m => ?_) (sup_le (mono le_rfl le_sup_left) (mono le_rfl le_sup_right))
  obtain ⟨a, h, b, h', rfl⟩ := Submodule.mem_sup.1 m
  convert Submodule.add_mem_sup (mul_mem_tensor n h) (mul_mem_tensor n h'); simp [mul_add]

theorem bot_tensor : tensor (⊥ : Submodule k (ι → k)) B = ⊥ := le_bot_iff.1 (tensor_le.2 (by simp +contextual [funext_iff]))
theorem tensor_bot : tensor A (⊥ : Submodule k (κ → k)) = ⊥ := le_bot_iff.1 (tensor_le.2 (by simp +contextual [funext_iff]))

omit [Finite ι] [Finite κ] in
theorem submoduleDirectSum_sup : submoduleDirectSum (A ⊔ A') (B ⊔ B') = submoduleDirectSum A B ⊔ submoduleDirectSum A' B' := by
  refine le_antisymm (fun v m => ?_) (sup_le (fun _ m => ⟨Submodule.mem_sup_left m.1, Submodule.mem_sup_left m.2⟩)
    fun _ m => ⟨Submodule.mem_sup_right m.1, Submodule.mem_sup_right m.2⟩)
  simp only [mem_submoduleDirectSum, Submodule.mem_sup] at m
  obtain ⟨⟨a, ha, a', ha', e⟩, b, hb, b', hb', e'⟩ := m
  exact Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext (Sum.rec (congrFun e) (congrFun e'))⟩

theorem map_tensor [Finite α] (f : Matrix α ι k) : (tensor A B).map (actₗ k (kroneckerOneRight κ f)) = tensor (A.map (actₗ k f)) B := by
  have := Fintype.ofFinite ι
  have e (v : ι → k) (w : κ → k) : act (kroneckerOneRight κ f) (fun i => v i.1 * w i.2) = fun i => act f v i.1 * w i.2 := by
    simp only [act_kroneckerOneRight]; simp [act_apply, Finset.sum_mul, mul_assoc]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (tensor_le.2 fun v m w n => ?_)) (tensor_le.2 ?_)
  · rw [Submodule.mem_comap, actₗ_apply, e]; exact mul_mem_tensor ⟨v, m, rfl⟩ n
  · rintro _ ⟨v, m, rfl⟩ w n; exact ⟨_, mul_mem_tensor m n, e v w⟩

theorem map_submoduleDirectSum_fromCols (f : Matrix α ι k) (g : Matrix α κ k) : (submoduleDirectSum A B).map (actₗ k (f.fromCols g)) = A.map (actₗ k f) ⊔ B.map (actₗ k g) := by
  ext; simp only [Submodule.mem_sup, Submodule.mem_map, actₗ_apply, act_fromCols, exists_exists_and_eq_and]
  exact ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2, e⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨Sum.elim x y, ⟨hx, hy⟩, h⟩⟩

def rename (e : ι ≃ κ) : Submodule k (ι → k) ≃o Submodule k (κ → k) := (Submodule.orderIsoMapComap (LinearEquiv.funCongrLeft k k e)).symm

omit [Finite ι] [Finite κ] in
@[simp] theorem mem_rename {e : ι ≃ κ} {A : Submodule k (ι → k)} {v} : v ∈ rename e A ↔ (fun i => v (e i)) ∈ A := .rfl

omit [Finite κ] in
theorem map_eq_rename (e : ι ≃ κ) : A.map (actₗ k (scalarMatrixOf k fun x a => x (e.symm a))) = rename e A :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ m => by simpa using m) fun v m => ⟨_, mem_rename.1 m, by simp⟩

end

theorem sup_bundle (h : Subbundle E) (h' : Subbundle F) (f : Matrix κ ι k) {G : X → Submodule k (κ → k)} (e : ∀ p, (E p).map (actₗ k f) ⊔ F p = G p)
    (r : ∀ p q, finrank k (G p) = finrank k (G q)) : Subbundle G :=
  (h.subbundle_directSum h').map (f.fromCols (scalarMatrixOf k fun x => x)) (fun p => by rw [map_submoduleDirectSum_fromCols, ← e]; congr; ext; simp) r

def rank (A : QuotientVectorBundle X) : ℕ := finrank k (A.top (Variety.proj.symm 0)) - finrank k (A.bot (Variety.proj.symm 0))

omit [Ground k] in
theorem finrank_eq (A : QuotientVectorBundle X) (p) : finrank k (A.top p) = finrank k (A.bot p) + A.rank := by
  rw [rank, ← A.top_bundle.rank_eq p (Variety.proj.symm 0), ← A.bot_bundle.rank_eq p (Variety.proj.symm 0), Nat.add_sub_of_le (Submodule.finrank_mono (A.le p))]

abbrev sub (h : Subbundle E) : QuotientVectorBundle X := ⟨h, .const ⊥, fun _ => bot_le⟩
abbrev quot (h : Subbundle E) : QuotientVectorBundle X := ⟨.const ⊤, h, fun _ => le_top⟩
abbrev pull (φ : Y → X) (m : Morphism φ) (A : QuotientVectorBundle X) : QuotientVectorBundle Y := ⟨m.pull A.top_bundle, m.pull A.bot_bundle, fun _ => A.le _⟩
abbrev add (A B : QuotientVectorBundle X) : QuotientVectorBundle X := ⟨A.top_bundle.subbundle_directSum B.top_bundle, A.bot_bundle.subbundle_directSum B.bot_bundle, fun p _ h => ⟨A.le p h.1, B.le p h.2⟩⟩

omit [Ground k] in
theorem finrank_mul (A B : QuotientVectorBundle X) (p) :
    finrank k ↥(tensor (A.bot p) (B.top p) ⊔ tensor (A.top p) (B.bot p)) + A.rank * B.rank = finrank k (tensor (A.top p) (B.top p)) := by
  have e : tensor (A.bot p) (B.top p) ⊓ tensor (A.top p) (B.bot p) = tensor (A.bot p) (B.bot p) :=
    le_antisymm (fun _ m => ⟨m.1.1, m.2.2⟩) (le_inf (mono le_rfl (B.le p)) (mono (A.le p) le_rfl))
  have := Submodule.finrank_sup_add_finrank_inf_eq (tensor (A.bot p) (B.top p)) (tensor (A.top p) (B.bot p))
  rw [e] at this; simp only [finrank_tensor, finrank_eq] at this ⊢; linarith

theorem mul_bundle (A B : QuotientVectorBundle X) : Subbundle fun p => tensor (A.bot p) (B.top p) ⊔ tensor (A.top p) (B.bot p) :=
  sup_bundle (A.bot_bundle.tensor B.top_bundle) (A.top_bundle.tensor B.bot_bundle) (scalarMatrixOf k fun x => x) (fun p => by congr; ext; simp) fun p q => by
    linarith [finrank_mul A B p, finrank_mul A B q, (A.top_bundle.tensor B.top_bundle).rank_eq p q]

omit [Ground k] in
theorem mul_le (A B : QuotientVectorBundle X) (p) : tensor (A.bot p) (B.top p) ⊔ tensor (A.top p) (B.bot p) ≤ tensor (A.top p) (B.top p) :=
  sup_le (mono (A.le p) le_rfl) (mono le_rfl (B.le p))

abbrev mul (A B : QuotientVectorBundle X) : QuotientVectorBundle X := ⟨A.top_bundle.tensor B.top_bundle, A.mul_bundle B, A.mul_le B⟩

theorem rank_sub (h : Subbundle E) (p) : (sub h).rank = finrank k (E p) := by simpa using ((sub h).finrank_eq p).symm

@[simp] theorem rank_add (A B : QuotientVectorBundle X) : (A.add B).rank = A.rank + B.rank := by
  have := (A.add B).finrank_eq (Variety.proj.symm 0)
  rw [finrank_submoduleDirectSum, finrank_submoduleDirectSum, finrank_eq, finrank_eq] at this; omega

@[simp] theorem rank_mul (A B : QuotientVectorBundle X) : (A.mul B).rank = A.rank * B.rank :=
  (add_left_cancel ((finrank_mul A B _).trans ((A.mul B).finrank_eq (Variety.proj.symm 0)))).symm

structure Covers (A B : QuotientVectorBundle X) (f : Matrix B.ι A.ι k) : Prop where
  top (p) : (A.top p).map (actₗ k f) = B.top p
  bot (p v) : v ∈ A.bot p ↔ v ∈ A.top p ∧ act f v ∈ B.bot p

theorem Covers.point {A B : QuotientVectorBundle X} {f} (h : A.Covers B f) (P : VPoint X V) :
    (P A.top).map (actₗ V f) = P B.top ∧ ∀ x, x ∈ P A.bot ↔ x ∈ P A.top ∧ act f x ∈ P B.bot :=
  ⟨(P.image_eq f A.top_bundle B.top_bundle h.top).symm, fun _ => P.mem_inter f A.top_bundle B.bot_bundle A.bot_bundle h.bot⟩

section
omit [Ground k]

private theorem finrank_comap {A B : QuotientVectorBundle X} {f : Matrix B.ι A.ι k} {p} (h : (A.top p).map (actₗ k f) = B.top p) :
    finrank k ↥(A.top p ⊓ (B.bot p).comap (actₗ k f)) + B.rank = finrank k (A.bot p) + A.rank := by
  have a := finrank_ker_add (A.top p) (actₗ k f)
  have b := finrank_ker_add (A.top p ⊓ (B.bot p).comap (actₗ k f)) (actₗ k f)
  rw [← Submodule.map_inf_eq_map_inf_comap, h, inf_eq_right.2 (B.le p), inf_assoc, inf_eq_right.2 (LinearMap.ker_le_comap _)] at b
  rw [h, finrank_eq, finrank_eq] at a; omega

variable {A B : QuotientVectorBundle X} {f : Matrix B.ι A.ι k}

theorem Covers.bot_eq (h : A.Covers B f) (p) : A.bot p = A.top p ⊓ (B.bot p).comap (actₗ k f) := Submodule.ext (h.bot p)

theorem Covers.map_bot (h : A.Covers B f) (p) : (A.bot p).map (actₗ k f) = B.bot p := by
  rw [h.bot_eq, ← Submodule.map_inf_eq_map_inf_comap, h.top, inf_eq_right.2 (B.le p)]

theorem Covers.rank_eq (h : A.Covers B f) : A.rank = B.rank := by
  have := finrank_comap (h.top (Variety.proj.symm 0))
  rw [← h.bot_eq] at this; omega

theorem Covers.of_rank (top : ∀ p, (A.top p).map (actₗ k f) = B.top p) (bot : ∀ p, (A.bot p).map (actₗ k f) ≤ B.bot p) (r : A.rank = B.rank) :
    A.Covers B f :=
  ⟨top, fun p => SetLike.ext_iff.1 <| Submodule.eq_of_le_of_finrank_eq (le_inf (A.le p) (Submodule.map_le_iff_le_comap.1 (bot p))) <| by
    have := finrank_comap (top p); omega⟩

end

theorem comap_bundle (h : Subbundle E) (B : QuotientVectorBundle X) {f : Matrix B.ι ι k} (e : ∀ p, (E p).map (actₗ k f) = B.top p) :
    Subbundle fun p => E p ⊓ (B.bot p).comap (actₗ k f) := h.inter B.bot_bundle f (fun _ _ => .rfl) fun p q =>
  add_right_cancel ((finrank_comap (A := sub h) (e p)).trans (finrank_comap (A := sub h) (e q)).symm)

theorem Covers.add {A B : QuotientVectorBundle X} {f} (h : A.Covers B f) (C) : (A.add C).Covers (B.add C) (scalarBlockSum₂ f (scalarMatrixOf k fun x => x)) := by
  refine ⟨fun p => Submodule.ext fun v => ?_, fun p v => by simp [h.bot p]; have := @C.le p; tauto⟩
  simp only [mem_submoduleDirectSum, ← h.top, Submodule.mem_map, actₗ_apply, act_scalarBlockSum₂, act_scalarMatrix_of_formula]
  refine ⟨?_, fun ⟨⟨x, m, e⟩, n⟩ => ⟨Sum.elim x (v <| .inr ·), ⟨m, n⟩, by ext (_ | _) <;> simp [e]⟩⟩
  rintro ⟨x, m, rfl⟩; exact ⟨⟨_, m.1, rfl⟩, m.2⟩

theorem Covers.mul {A B : QuotientVectorBundle X} {f} (h : A.Covers B f) (C) : (A.mul C).Covers (B.mul C) (kroneckerOneRight _ f) :=
  .of_rank (by simp [map_tensor, h.top]) (by simp [map_tensor, h.top, h.map_bot, Submodule.map_sup]) (by simp [h.rank_eq])

end QuotientVectorBundle

variable (X) in
def Vect := Quot fun A B : QuotientVectorBundle X => ∃ f, A.Covers B f

def QuotientVectorBundle.cls (A : QuotientVectorBundle X) : Vect X := Quot.mk _ A

omit [Ground k] in
theorem QuotientVectorBundle.Covers.cls_eq {A B : QuotientVectorBundle X} {f} (h : A.Covers B f) : A.cls = B.cls := Quot.sound ⟨f, h⟩

namespace QuotientVectorBundle
variable {A B : QuotientVectorBundle X}

theorem cls_eq_of_onto (f : Matrix B.ι A.ι k) (top : ∀ p, (A.top p).map (actₗ k f) ⊔ B.bot p = B.top p)
    (bot : ∀ p, (A.bot p).map (actₗ k f) ≤ B.bot p) (r : A.rank = B.rank) : A.cls = B.cls := by
  let O : QuotientVectorBundle X := ⟨B.bot_bundle, B.bot_bundle, fun _ => le_rfl⟩
  have z : O.rank = 0 := Nat.sub_self _
  have one {ι : Type} [Finite ι] : actₗ k (scalarMatrixOf (ι := ι) k fun x => x) = .id := LinearMap.ext (by simp)
  refine (Covers.of_rank (A := A.add O) (f := (scalarMatrixOf k fun x => x).fromCols 0) ?_ ?_ ?_).cls_eq.symm.trans
    (Covers.of_rank (f := f.fromCols (scalarMatrixOf k fun x => x)) ?_ ?_ ?_).cls_eq
  all_goals first | (intro p; simp [O, map_submoduleDirectSum_fromCols, one, top, bot]) | simp [z, r]

theorem cls_eq_of_rank_zero (h : A.rank = 0) (h' : B.rank = 0) : A.cls = B.cls :=
  cls_eq_of_onto 0 (fun p => by simpa using Submodule.eq_of_le_of_finrank_eq (B.le p) (by simp [finrank_eq, h'])) (by simp) (h.trans h'.symm)

omit [Ground k] in
theorem cls_eq_of_rename (e : A.ι ≃ B.ι) (h : ∀ p, rename e (A.top p) = B.top p ∧ rename e (A.bot p) = B.bot p) : A.cls = B.cls :=
  Covers.cls_eq ⟨fun p => (map_eq_rename _ e).trans (h p).1, fun p v => by simpa [← (h p).2] using @A.le p v⟩

variable (A B) (C : QuotientVectorBundle X)

private theorem add_comm' : (A.add B).cls = (B.add A).cls := cls_eq_of_rename (.sumComm ..) fun p => by constructor <;> ext <;> simp [and_comm]

private theorem mul_comm' : (A.mul B).cls = (B.mul A).cls := cls_eq_of_rename (.prodComm ..) fun p => by
  have e (S : Submodule k (A.ι → k)) (T : Submodule k (B.ι → k)) : rename (.prodComm ..) (tensor S T) = tensor T S := by ext; simp [and_comm]
  simp [e, sup_comm]

private theorem mul_assoc' : ((A.mul B).mul C).cls = (A.mul (B.mul C)).cls := cls_eq_of_rename (.prodAssoc ..) fun p => by
  have e (S : Submodule k (A.ι → k)) (T : Submodule k (B.ι → k)) (U : Submodule k (C.ι → k)) :
      rename (.prodAssoc ..) (tensor (tensor S T) U) = tensor S (tensor T U) := by ext; constructor <;> simp +contextual
  simp [e, sup_tensor, tensor_sup, sup_assoc]

private theorem mul_add' : (A.mul (B.add C)).cls = ((A.mul B).add (A.mul C)).cls := cls_eq_of_rename (.prodSumDistrib ..) fun p => by
  have e (S : Submodule k (A.ι → k)) (T : Submodule k (B.ι → k)) (U : Submodule k (C.ι → k)) :
      rename (.prodSumDistrib ..) (tensor S (submoduleDirectSum T U)) = submoduleDirectSum (tensor S T) (tensor S U) := by ext; simp; grind
  simp [e, submoduleDirectSum_sup]

private theorem mul_one' : (A.mul (sub (ι := Unit) (.const ⊤))).cls = A.cls := cls_eq_of_rename (.prodPUnit _) fun p => by
  have e (S : Submodule k (A.ι → k)) : rename (.prodPUnit _) (tensor S ⊤) = S := by ext; simp
  simp [e, tensor_bot]

end QuotientVectorBundle

namespace Vect

omit [Ground k] in
@[induction_eliminator] theorem ind {p : Vect X → Prop} (cls : ∀ A : QuotientVectorBundle X, p A.cls) (x) : p x := Quot.ind cls x

def lift {T : Sort*} (χ : QuotientVectorBundle X → T) (h : ∀ (A B : QuotientVectorBundle X) f, A.Covers B f → χ A = χ B) : Vect X → T := Quot.lift χ fun A B ⟨f, c⟩ => h A B f c

omit [Ground k] in
@[simp] theorem lift_cls {T : Sort*} (χ : QuotientVectorBundle X → T) (h) (A : QuotientVectorBundle X) : lift χ h A.cls = χ A := rfl

def out (x : Vect X) : QuotientVectorBundle X := Quot.out x

omit [Ground k] in
@[simp] theorem cls_out (x : Vect X) : x.out.cls = x := Quot.out_eq x

open Classical in
def of (E : X → Submodule k (ι → k)) : Vect X := if h : Subbundle E then (QuotientVectorBundle.sub h).cls else (QuotientVectorBundle.sub (ι := ι) (.const ⊥)).cls

theorem of_eq (h : Subbundle E) : of E = (QuotientVectorBundle.sub h).cls := by simp [of, h]

private def op (F : QuotientVectorBundle X → QuotientVectorBundle X → QuotientVectorBundle X) (comm : ∀ A B, (F A B).cls = (F B A).cls) (h : ∀ A B f, A.Covers B f → ∀ C, (F A C).cls = (F B C).cls) :
    Vect X → Vect X → Vect X :=
  Quot.lift₂ (fun A B => (F A B).cls) (fun C A B ⟨f, c⟩ => by rw [comm, h A B f c, comm]) fun A B C ⟨f, c⟩ => h A B f c C

instance : CommSemiring (Vect X) :=
  letI : Zero (Vect X) := ⟨(QuotientVectorBundle.sub (ι := Empty) (.const ⊥)).cls⟩
  letI : One (Vect X) := ⟨(QuotientVectorBundle.sub (ι := Unit) (.const ⊤)).cls⟩
  letI : Add (Vect X) := ⟨op .add QuotientVectorBundle.add_comm' fun _ _ _ c C => (c.add C).cls_eq⟩
  letI : Mul (Vect X) := ⟨op .mul QuotientVectorBundle.mul_comm' fun _ _ _ c C => (c.mul C).cls_eq⟩
  have z : (QuotientVectorBundle.sub (X := X) (ι := Empty) (.const ⊥)).rank = 0 := Nat.sub_self _
  have add_comm : ∀ x y : Vect X, x + y = y + x := ind fun A => ind A.add_comm'
  have mul_comm : ∀ x y : Vect X, x * y = y * x := ind fun A => ind A.mul_comm'
  have add_zero : ∀ x : Vect X, x + 0 = x := ind fun A => QuotientVectorBundle.cls_eq_of_rename (.sumEmpty ..) fun p => by constructor <;> ext <;> simp [funext_iff]
  have mul_zero : ∀ x : Vect X, x * 0 = 0 := ind fun A => QuotientVectorBundle.cls_eq_of_rank_zero (by simp [z]) z
  have mul_one : ∀ x : Vect X, x * 1 = x := ind QuotientVectorBundle.mul_one'
  have left_distrib : ∀ x y z : Vect X, x * (y + z) = x * y + x * z := ind fun A => ind fun B => ind (A.mul_add' B)
  { add_comm, mul_comm, add_zero, mul_zero, mul_one, left_distrib
    nsmul := nsmulRec
    add_assoc := ind fun A => ind fun B => ind fun C => QuotientVectorBundle.cls_eq_of_rename (.sumAssoc ..) fun p => by constructor <;> ext <;> simp [and_assoc]
    mul_assoc := ind fun A => ind fun B => ind (A.mul_assoc' B)
    zero_add x := (add_comm ..).trans (add_zero x)
    zero_mul x := (mul_comm ..).trans (mul_zero x)
    one_mul x := (mul_comm ..).trans (mul_one x)
    right_distrib x y z := by simp only [mul_comm _ z, left_distrib] }

theorem cls_add (A B : QuotientVectorBundle X) : A.cls + B.cls = (A.add B).cls := rfl
theorem cls_mul (A B : QuotientVectorBundle X) : A.cls * B.cls = (A.mul B).cls := rfl
theorem cls_eq_zero {A : QuotientVectorBundle X} (h : A.rank = 0) : A.cls = 0 := QuotientVectorBundle.cls_eq_of_rank_zero h (Nat.sub_self _)
theorem one_def : (1 : Vect X) = (QuotientVectorBundle.sub (ι := Unit) (.const ⊤)).cls := rfl
@[simp] theorem of_bot : of (ι := ι) (fun _ : X => ⊥) = 0 := (of_eq (.const ⊥)).trans (cls_eq_zero (Nat.sub_self _))

theorem cls_eq_of {A : QuotientVectorBundle X} (h : ∀ p, A.bot p = ⊥) : A.cls = of A.top := by
  rw [of_eq A.top_bundle]; exact QuotientVectorBundle.cls_eq_of_rename (.refl _) fun p => ⟨rfl, h p⟩

theorem of_directSum₂ (h : Subbundle E) (h' : Subbundle F) : of (fun p => submoduleDirectSum (E p) (F p)) = of E + of F := by
  rw [of_eq h, of_eq h', cls_add, cls_eq_of fun _ => by ext; simp [funext_iff]]

theorem of_tensor (h : Subbundle E) (h' : Subbundle F) : of (fun p => tensor (E p) (F p)) = of E * of F := by
  rw [of_eq h, of_eq h', cls_mul, cls_eq_of (by simp [QuotientVectorBundle.tensor_bot, QuotientVectorBundle.bot_tensor])]

theorem of_eq_of (h : Subbundle E) (h' : Subbundle F) (f : Matrix κ ι k) (e : ∀ p, (E p).map (actₗ k f) = F p)
    (i : ∀ p, ∀ v ∈ E p, act f v = 0 → v = 0) : of E = of F := by
  rw [of_eq h, of_eq h']; exact QuotientVectorBundle.Covers.cls_eq (f := f) ⟨e, fun p v => ⟨by simp +contextual, fun m => i p v m.1 m.2⟩⟩

theorem of_rename (h : Subbundle E) (e : ι ≃ κ) (q : ∀ p, QuotientVectorBundle.rename e (E p) = F p) : Subbundle F ∧ of F = of E := by
  have r (p) : finrank k (F p) = finrank k (E p) := q p ▸ ((LinearEquiv.funCongrLeft k k e).ofSubmodule' _).finrank_eq
  have b : Subbundle F := h.map _ (fun p => (QuotientVectorBundle.map_eq_rename _ e).trans (q p)) (by simpa only [r] using h.rank_eq)
  exact ⟨b, by rw [of_eq h, of_eq b]; exact (QuotientVectorBundle.cls_eq_of_rename e (by simpa using q)).symm⟩

@[simp] theorem of_top : of (ι := ι) (fun _ : X => ⊤) = Nat.card ι := by
  have r {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) := (of_rename (X := X) (.const ⊤) e fun _ => map_top _).2
  rw [← r (Finite.equivFin ι)]
  induction Nat.card ι with
  | zero => simp [Subsingleton.elim (⊤ : Submodule k (Fin 0 → k)) ⊥]
  | succ n ih =>
    rw [r ((Equiv.sumCongr (.refl _) (.ofUnique Unit _)).trans finSumFinEquiv), Nat.cast_succ, ← ih, one_def, ← of_eq, ← of_directSum₂ (.const _) (.const _)]
    congr; ext; simp

def pull (φ : Y → X) (m : Morphism φ := by fun_prop) : Vect X →+* Vect Y where
  toFun := lift (fun A => (A.pull φ m).cls) fun _ _ f c => QuotientVectorBundle.Covers.cls_eq (f := f) ⟨fun _ => c.top _, fun _ => c.bot _⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' := ind fun _ => ind fun _ => rfl
  map_mul' := ind fun _ => ind fun _ => rfl

theorem pull_cls {φ : Y → X} (m : Morphism φ) (A : QuotientVectorBundle X) : pull φ m A.cls = (A.pull φ m).cls := rfl
theorem pull_of {φ : Y → X} (m : Morphism φ) (h : Subbundle E) : pull φ m (of E) = of fun p => E (φ p) := by rw [of_eq h, of_eq (m.pull h)]; rfl
@[simp] theorem pull_id (x : Vect X) : pull (fun p : X => p) .id x = x := by induction x; rfl
@[simp] theorem pull_pull {φ : Y → X} {ψ : Z → Y} (m : Morphism φ) (m' : Morphism ψ) (x : Vect X) :
    pull ψ m' (pull φ m x) = pull (fun p => φ (ψ p)) (m.comp m') x := by induction x; rfl

end Vect
end GaussianFoundations.Points
