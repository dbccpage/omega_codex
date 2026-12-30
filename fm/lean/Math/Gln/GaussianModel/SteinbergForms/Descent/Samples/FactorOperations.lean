import Gln.GaussianModel.SteinbergForms.Descent.Samples.SimpleModuleCube

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations Lin.Sub Finset

variable {Ω Ω' : Lin} {Q I J : Type} [Preorder J]

section
variable {B : Q → FreeIntComplex} {B' : FreeIntComplex} (T : ∀ i, Oper Ω (B i) J J) {L M : List Q}

def chain : List Q → Cx Ω J → Cx Ω J
  | [], X => X
  | i :: L, X => chain L ((T i).act X)

def chainIso : ∀ L {X Y : Cx Ω J}, X.Iso Y → (chain T L X).Iso (chain T L Y)
  | [], _, _, e => e
  | i :: L, _, _, e => chainIso L ((T i).actIso e)

variable (B) in
def ambientProd : List Q → FreeIntComplex
  | [] => point
  | i :: L => (B i).mul (ambientProd L)

def whole : ∀ L, Oper Ω (ambientProd B L) J J
  | [] => idle Ω J
  | i :: L => (T i).comp (whole L)

def wholeIso : ∀ L X, (chain T L X).Iso ((whole T L).act X)
  | [], X => trivialActionIso X
  | i :: L, X => (wholeIso L _).trans ((T i).compIso _ X)

theorem whole_map (φ : GaussianFoundations.Hom Ω Ω') : ∀ L, (whole T L).map φ = whole (fun i => (T i).map φ) L
  | [] => simpleModuleCube_map φ
  | _ :: L => (map_comp ..).trans (congrArg _ (whole_map φ L))

variable {T}

theorem chain_comm {U : Oper Ω B' J J} (c : ∀ i ∈ L, Oper.Commute U (T i) (T i) U) (X) : Nonempty ((chain T L (U.act X)).Iso (U.act (chain T L X))) := by
  induction L generalizing X with
  | nil => exact ⟨.refl _⟩
  | cons i L ih => rw [List.forall_mem_cons] at c; exact ⟨(chainIso T L (c.1.iso X)).trans (ih c.2 _).some⟩

theorem chain_erase [DecidableEq Q] {i} (c : ∀ j ≠ i, Oper.Commute (T i) (T j) (T j) (T i)) (d : L.Nodup) (m : i ∈ L) (X) :
    Nonempty ((chain T L X).Iso ((T i).act (chain T (L.erase i) X))) := by
  induction L generalizing X with
  | nil => simp at m
  | cons j L ih =>
    obtain rfl | n := eq_or_ne j i
    · rw [List.erase_cons_head]; exact chain_comm (fun k m => c k (by grind)) X
    · rw [List.erase_cons_tail (by simpa)]; exact ih (by grind) (by grind) _
end

variable [DecidableEq Q] [DecidableEq I] [Fintype I] {B : FreeIntComplex} {L : List Q} {i j : Q} {S : Finset (Q × I)}

def sect (i : Q) : I ↪ Q × I := ⟨(i, ·), Prod.mk_right_injective i⟩

def row (i : Q) : Finset (Q × I) →o Finset I := ⟨fun S => univ.filter fun k => (i, k) ∈ S, fun _ _ l _ => by simpa using @l _⟩

@[simp] theorem sect_apply (k : I) : sect i k = (i, k) := id rfl
@[simp, grind =] theorem mem_row {k} : k ∈ row i S ↔ (i, k) ∈ S := mem_filter_univ k
@[simp high, grind =] theorem mem_sect {R : Finset I} {p} : p ∈ R.map (sect i) ↔ p.1 = i ∧ p.2 ∈ R := by cases p; simp; tauto
@[simp] theorem row_sect (R : Finset I) : row i (R.map (sect i)) = R := by ext; simp

variable (Q I J) in
abbrev Both := Finset (Q × I) × (Q → J)

@[simps] def lift (i : Q) (ω : Oper Ω B (Finset I) J) : Oper Ω B (Both Q I J) (Both Q I J) where
  sub p := ω.sub (p.2 i)
  corner a p := (p.1 \ univ.map (sect i) ∪ (ω.corner a (p.2 i)).map (sect i), p.2)
  sub_mono _ _ l := ω.sub_mono (l.2 i)
  corner_mono a _ _ l := ⟨union_subset_union (sdiff_subset_sdiff l.1 le_rfl) (map_subset_map.2 (ω.corner_mono a (l.2 i))), l.2⟩
  support r _ := ⟨union_subset_union_right (map_subset_map.2 (ω.support r _)), le_rfl⟩
  d_mem := ω.d_mem
  graded {p _} c := ω.graded fun n R => c n (p.1 \ univ.map (sect i) ∪ R.map (sect i), p.2)

theorem lift_commute (ω ω' : Oper Ω B (Finset I) J) (n : j ≠ i) : Oper.Commute (lift i ω) (lift j ω') (lift j ω') (lift i ω) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => Prod.ext (by ext; simp; grind) rfl⟩

variable (ω : Q → Oper Ω B (Finset I) J)

abbrev run (L : List Q) (V : Cx Ω (Finset (Q × I))) : Cx Ω (Both Q I J) := chain (fun i => lift i (ω i)) L (V.comap Prod.fst monotone_fst)

@[simp] theorem whole_snd (a p) : ((whole (fun i => lift i (ω i)) L).corner a p).2 = p.2 := by
  induction L with
  | nil => rfl
  | cons i L ih => exact ih _

variable {ω} {P : Class Ω}

theorem whole_corner {a p k} (m : (i, k) ∈ ((whole (fun i => lift i (ω i)) L).corner a p).1) : (i, k) ∈ p.1 ∨ ∃ a, k ∈ (ω i).corner a (p.2 i) := by
  induction L with
  | nil => exact .inl m
  | cons j L ih =>
    obtain m | m := mem_union.1 m
    · exact ih (Finset.mem_sdiff.1 m).1
    · obtain ⟨rfl, m⟩ := mem_sect.1 m; rw [whole_snd] at m; exact .inr ⟨_, m⟩

theorem whole_mem {p : Both Q I J} (o : ∀ i ∈ L, P ((ω i).sub (p.2 i))) : P ((whole (fun i => lift i (ω i)) L).sub p) := by
  induction L with
  | nil => exact P.top
  | cons i L ih => rw [List.forall_mem_cons] at o; exact P.inf (P.right (ih o.2)) (P.inter fun a => P.comap (by simpa using o.1))

theorem whole_slice {p : Both Q I J} {k} (d : L.Nodup) (m : i ∈ L) (o : ∀ j ≠ i, P ((ω j).sub (p.2 j))) (s : P (slice (ω i) (p.2 i) (k ∈ ·))) :
    P (slice (whole (fun i => lift i (ω i)) L) p ((i, k) ∈ ·.1)) := by
  induction L with
  | nil => simp at m
  | cons j L ih =>
    obtain rfl | n := eq_or_ne i j; swap
    · exact slice_comp_mem (by simp [n]) (fun a => by simpa using o j n.symm) (ih (by grind) (by grind))
    refine (congrArg P.Mem (slice_comp (lift i (ω i)) ..)).mpr (P.inf (P.right (whole_mem fun j _ => o j (by grind))) (P.inter fun a => P.comap ?_))
    convert s using 1; ext; simp [mem_slice]

theorem chain_sub_congr {X : Cx Ω (Both Q I J)} {v w : Q → J} (x : ∀ n S, X.sub n (S, v) = X.sub n (S, w)) (e : ∀ i ∈ L, v i = w i) (n S) :
    (chain (fun i => lift i (ω i)) L X).sub n (S, v) = (chain (fun i => lift i (ω i)) L X).sub n (S, w) := by
  induction L generalizing X with
  | nil => exact x n S
  | cons i L ih => rw [List.forall_mem_cons] at e; exact ih (X := (lift i (ω i)).act X) (fun n S => by ext; simp [x, e.1]) e.2

theorem chain_mem {X : Cx Ω (Both Q I J)} {w : Q → J} {A : Finset (Q × I)} (x : ∀ n, ∀ S ⊆ A, P (X.sub n (S, w)))
    (o : ∀ i ∈ L, P ((ω i).sub (w i)) ∧ ∀ a, ((ω i).corner a (w i)).map (sect i) ⊆ A) : ∀ n, ∀ S ⊆ A, P ((chain (fun i => lift i (ω i)) L X).sub n (S, w)) := by
  induction L generalizing X with
  | nil => exact x
  | cons i L ih =>
    rw [List.forall_mem_cons] at o
    exact ih (X := (lift i (ω i)).act X) (fun n S s => P.inf (P.right o.1.1) (P.inter fun a => P.comap (x _ _ (union_subset (sdiff_subset.trans s) (o.1.2 a))))) o.2

variable (ω L) in
def every : Oper Ω (ambientProd (fun _ => B) L) (Finset (Q × I)) (Q → J) :=
  onto (via Prod.fst monotone_fst (whole (fun i => lift i (ω i)) L)) (∅, ·) (monotone_const.prodMk monotone_id)

variable (ω L) in
def everyIso (V) : ((run ω L V).comap (∅, ·) (monotone_const.prodMk monotone_id)).Iso ((every L ω).act V) := isoComap (wholeIso _ L (V.comap Prod.fst monotone_fst)) _ _

theorem every_map (φ : GaussianFoundations.Hom Ω Ω') : (every L ω).map φ = every L fun i => (ω i).map φ :=
  congrArg (fun T => onto (via Prod.fst monotone_fst T) (∅, ·) (monotone_const.prodMk monotone_id)) (whole_map (fun i => lift i (ω i)) φ L)

end SteinbergForms.Descent.Sample
