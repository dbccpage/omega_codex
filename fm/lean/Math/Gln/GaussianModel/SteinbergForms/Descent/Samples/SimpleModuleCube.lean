import Gln.GaussianModel.SteinbergForms.Descent.Samples.KoszulOperations

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations Lin.Sub Finset SteinbergRankThree.Picard.Slices

variable {Ω Ω' : Lin} {J J' J'' I β : Type} [Preorder J] [Preorder J'] [Preorder J''] [DecidableEq I] {B B' : FreeIntComplex}

section
variable {A E Q : Cx Ω J} {P : J → Class Ω}

theorem isQuasi_of (f : A.Hom E) (a : ∀ n j, ∀ y ∈ E.sub n j, E.d.app y = 0 → ∃ x ∈ A.cycles n j, y - f.mat.app x ∈ E.bounds n j)
    (b : ∀ n j, ∀ x ∈ A.sub n j, ∀ y ∈ E.sub (n - 1) j, E.d.app y = f.mat.app x → x ∈ A.bounds n j) : f.IsQuasi :=
  ⟨fun n j y m => let ⟨x, p, q⟩ := a n j y m.1 m.2; mem_sup.2 ⟨_, ⟨x, p, rfl⟩, _, q, by abel⟩, fun n j x ⟨m, y, p, q⟩ => b n j x m.1 y p q⟩

theorem isQuasi_of_bijective (f : A.Hom E) (a : ∀ {n j}, ∀ y ∈ E.sub n j, ∃ x ∈ A.sub n j, f.mat.app x = y)
    (b : ∀ {n j}, ∀ x ∈ A.sub n j, f.mat.app x = 0 → x = 0) : f.IsQuasi := by
  refine isQuasi_of f (fun n j y m z => ?_) fun n j x p y m e => ?_ <;> obtain ⟨u, k, rfl⟩ := a y m
  · exact ⟨u, ⟨k, b _ (A.d_mem k) (by rwa [← f.comm])⟩, by simp⟩
  · exact ⟨u, k, sub_eq_zero.1 (b _ (sub_mem (Cx.d_mem_pred k) p) (by rw [map_sub, ← f.comm, e, sub_self]))⟩

theorem isQuasi_comp {f : A.Hom E} {g : E.Hom Q} (p : f.IsQuasi) (q : g.IsQuasi) : (g.comp f).IsQuasi :=
  ⟨fun n j => by grw [q.surj, p.surj, Lin.Sub.map_sup, g.map_bounds, Lin.Sub.map_map, sup_assoc, sup_idem]; rfl,
    fun n j x m => p.inj n j ⟨m.1, q.inj n j ⟨f.map_cycles n j ⟨x, m.1, rfl⟩, by simpa using (Lin.Sub.mem_inf.1 m).2⟩⟩⟩

variable [Ranked Ω]

theorem h_eq_of_cl (a : A.In P) (e : E.In P) (c : cl P A = cl P E) : A.h = E.h := by
  simpa only [QuasiIsoClass.lift_cl _ _ a, QuasiIsoClass.lift_cl _ _ e] using congrArg (QuasiIsoClass.lift (·.h) fun _ _ _ _ _ q => q.h_eq) c

theorem cl_eq_zero (e : E.In P) : cl P E = Triangles.zero ↔ ∀ n j, E.h n j = 0 :=
  ⟨fun c => by simp [h_eq_of_cl e .zero c], fun z => (Cx.Hom.IsQuasi.cl_eq (f := .zero E (.zero Ω J))
    (Cx.Hom.isQuasi_iff.2 fun n j => ((Cx.Hom.h_cone_le ..).trans (by simp [z])).antisymm (Cx.h_nonneg ..)) e .zero)⟩

theorem unshift_zero : Triangles.shift.symm (Triangles.zero : QuasiIsoClass P) = Triangles.zero :=
  (unshift_cl .zero).trans ((cl_eq_zero (Cx.In.zero.shift _)).2 (by simp))
end

theorem mem_act (T : Oper Ω B J J') (G : Cx Ω J) {n j} {x : G.ι × B.κ → Ω.M} :
    x ∈ (T.act G).sub n j ↔ (∀ i, (fun a => x (i, a)) ∈ T.sub j) ∧ ∀ a, (fun i => x (i, a)) ∈ G.sub (n - B.deg a) (T.corner a j) := by simp

open Classical in
def slice (T : Oper Ω B J J') (j : J') (p : J → Prop) : Ω.Sub B.κ := T.sub j ⊓ ker (keep fun a => ¬p (T.corner a j))

theorem mem_slice {T : Oper Ω B J J'} {j p x} : x ∈ slice T j p ↔ x ∈ T.sub j ∧ ∀ a, ¬p (T.corner a j) → x a = 0 := by simp [slice, funext_iff]

theorem slice_comp (T : Oper Ω B J J') (U : Oper Ω B' J' J'') (j p) : slice (T.comp U) j p = U.apply (fun _ i => slice T i p) j := by
  ext x; rw [mem_slice]; simp [mem_slice]; grind

theorem slice_comp_mem {P : Class Ω} {T : Oper Ω B J J'} {U : Oper Ω B' J' J''} {j p q} (e : ∀ a i, p (T.corner a i) ↔ q i) (t : ∀ b, P (T.sub (U.corner b j)))
    (u : P (slice U j q)) : P (slice (T.comp U) j p) := by
  convert P.inf (P.right u) (P.inter fun b => P.comap (f := .pull (·, b)) (t b))
  ext x; rw [mem_slice]; simp [mem_slice, e]; grind

theorem part_eq (T : Oper Ω B (Finset I) J') (j S) :
    (T.sub j).map (keep (T.corner · j = S)) = slice T j (S ⊆ ·) ⊓ ker (keep (T.corner · j ≠ S)) := by
  refine le_antisymm (map_le_iff.2 fun x h => Lin.Sub.mem_inf.2 ⟨mem_slice.2 ⟨?_, by simp; grind⟩, by simp +contextual [funext_iff]⟩) fun x h => ?_
  · simpa using T.graded (fun _ U => if U = S then 1 else 0) h
  · simp [mem_slice, funext_iff] at h; exact ⟨x, h.1.1, by simpa [funext_iff, eq_comm] using h.2⟩

theorem slice_map (T : Oper Ω B J J') (φ : GaussianFoundations.Hom Ω Ω') (j p) : slice (T.map φ) j p = φ (slice T j p) := by simp [slice]; rfl

abbrev point : FreeIntComplex := ⟨Unit, fun _ => 0, 0, by simp, fun r => (r rfl).elim⟩

variable (Ω J) in
@[simps] def idle : Oper Ω point J J := ⟨fun _ => ⊤, fun _ S => S, monotone_const, fun _ => monotone_id, by simp, by simp, by simp⟩

def trivialActionIso (G : Cx Ω J) : G.Iso ((idle Ω J).act G) := ⟨⟨.pull Prod.fst, by simp [FreeIntComplex.sign], by simp⟩, .pull (·, ()), by simp, by simp, by simp +contextual⟩

@[simp] theorem simpleModuleCube_map (φ : GaussianFoundations.Hom Ω Ω') : (idle Ω J).map φ = idle Ω' J := oper_ext (by simp) fun _ _ => rfl

abbrev three : FreeIntComplex where
  κ := Option Bool
  deg a := a.elim 1 fun _ => 0
  d := .of (fun x a => a.elim (x (some true) + x (some false)) fun _ => 0) (by rintro _ _ _ _ _ _ (_ | _) <;> simp)
  dd x := by ext (_ | _) <;> simp
  support {_ b} r := of_row_ne_zero r (fun a => (b.elim 1 fun _ => 0 : ℤ) = a.elim 1 (fun _ => 0) + 1) fun x h => by
    cases b <;> simp; rw [h (some true) rfl, h (some false) rfl]; rfl

variable (Ω) in
def step (k : Bool → I) : Oper Ω three (Finset I) (Finset I) where
  sub S := inter fun a : {a // k a ∉ S} => ker (.pull fun _ : Unit => some a.1)
  corner _ S := S
  sub_mono _ _ l _ h := mem_inter.2 fun a => mem_inter.1 h ⟨a, fun m => a.2 (l m)⟩
  corner_mono _ := monotone_id
  support _ := le_rfl
  d_mem := by simp [funext_iff]
  graded := by simp +contextual [funext_iff, -Bool.forall_bool]

variable {k : Bool → I} {G : Cx Ω (Finset I)}

@[simp] theorem step_corner (a S) : (step Ω k).corner a S = S := rfl

@[simp] theorem mem_step {S x} : Membership.mem (α := no_index _) (γ := no_index _) ((step Ω k).sub S) x ↔
    (k false ∉ S → x (some false) = 0) ∧ (k true ∉ S → x (some true) = 0) := by simp [step, funext_iff]

theorem step_mem (P : Class Ω) (S) : P ((step Ω k).sub S) := by unfold step; in_class

abbrev triple {ι M : Type} (u v w : ι → M) (p : ι × Option Bool) : M := p.2.elim (w p.1) fun b => if b then u p.1 else v p.1

theorem cl_step [Ranked Ω] {P : J → Class Ω} {f : J → Finset I} (m : Monotone f) (g : (G.comap f m).In P) {p : Bool → Prop} [DecidablePred p]
    (e : ∀ a j, k a ∈ f j ↔ p a) : cl P (((step Ω k).act G).comap f m) =
      if p true ↔ p false then Triangles.shift.symm^[if p true then 0 else 1] (cl P (G.comap f m)) else Triangles.zero := by
  have s : (((step Ω k).act G).comap f m).In P := (onto (step Ω k) f m).isIn_act (fun _ => step_mem ..) fun n _ j => g n j
  split_ifs with c t
  · refine (Cx.Hom.IsQuasi.cl_eq (A := G.comap f m) (E := ((step Ω k).act G).comap f m) (f := ⟨.of (fun x => triple x (-x) 0) ?a, fun x => ?b, ?c⟩) ?_ g s).symm
    case a => rintro _ _ _ _ _ _ ⟨_, _ | _ | _⟩ <;> simp [triple]
    case b => ext ⟨_, _ | _ | _⟩ <;> simp [triple, FreeIntComplex.sign, Mat.app_fun_neg]
    case c => simp +contextual [e, ← c, t, Option.forall, triple, ← Pi.neg_def]
    refine isQuasi_of _ (fun n j y h z => ?_) fun n j x _ y h z => ?_ <;> replace h := (mem_act (step Ω k) G (j := f j)).1 h <;>
      simp [funext_iff, Option.forall, FreeIntComplex.sign, triple, forall_and] at z
    · refine ⟨fun i => y (i, some true), Cx.mem_cycles.2 ⟨by simpa using h.2 (some true), funext z.2.2⟩, triple 0 (fun i => y (i, none)) 0, ?_, ?_⟩
      · exact (mem_act (step Ω k) G (j := f j)).2 (by simpa [e, ← c, t, Option.forall, triple] using h.2 none)
      ext ⟨i, _ | _ | _⟩ <;> simp [triple, FreeIntComplex.sign]; grind
    · exact ⟨fun i => y (i, some true), by simpa using h.2 (some true), funext z.2.2⟩
  · have u : ¬p false := by tauto
    refine Eq.trans (Cx.Hom.IsQuasi.cl_eq (A := (G.comap f m).shift (-1)) (E := ((step Ω k).act G).comap f m)
      (f := ⟨.of (fun x => triple 0 0 x) ?d, fun x => ?b, ?c⟩) ?_ (g.shift (-1)) s).symm (unshift_cl g).symm
    case d => rintro _ _ _ _ _ _ ⟨_, _ | _ | _⟩ <;> simp [triple]
    case b => ext ⟨_, _ | _ | _⟩ <;> simp [triple, FreeIntComplex.sign]
    case c => simp [Option.forall, triple, sub_eq_add_neg]
    refine isQuasi_of_bijective _ (fun {_ j} y h => ?_) fun x _ z => ?_
    · replace h := (mem_act (step Ω k) G (j := f j)).1 h
      have z := h.1; simp [e, t, u] at z
      exact ⟨fun i => y (i, none), h.2 none, by ext ⟨i, _ | _ | _⟩ <;> simp [triple, z]⟩
    · exact funext fun i => by simpa [triple] using congrFun z (i, none)
  refine (cl_eq_zero s).2 fun n j => excess_eq_zero₂.2 fun y h => ?_
  obtain ⟨h, z⟩ := Cx.mem_cycles.1 h
  obtain ⟨a, b⟩ := (mem_act (step Ω k) G (j := f j)).1 h
  simp [funext_iff, Option.forall, FreeIntComplex.sign, forall_and, e] at z a
  by_cases t : p true
  · have u : ¬p false := by tauto
    refine ⟨triple (fun i => y (i, none)) 0 0, (mem_act (step Ω k) G (j := f j)).2 (by simpa [e, t, Option.forall, triple] using b none), ?_⟩
    ext ⟨i, _ | _ | _⟩ <;> have := z.1 i <;> simp [triple, FreeIntComplex.sign, a.1 i u, neg_add_eq_zero] at this ⊢; exact this
  · have u : p false := by tauto
    refine ⟨triple 0 (fun i => y (i, none)) 0, (mem_act (step Ω k) G (j := f j)).2 (by simpa [e, u, Option.forall, triple] using b none), ?_⟩
    ext ⟨i, _ | _ | _⟩ <;> have := z.1 i <;> simp [triple, FreeIntComplex.sign, a.2 i t, neg_add_eq_zero] at this ⊢; exact this

theorem exists_step_quasi (n : k true ≠ k false) (g : ∀ n S, G.sub n (S.erase (k false)) = G.sub n S) :
    ∃ f : G.Hom (((step Ω k).act G).arrow (k false) ⊤).cone, f.IsQuasi := by
  have g' (n S) : G.sub n (insert (k false) S) = G.sub n S := by rw [← g, erase_insert_eq_erase, g]
  refine ⟨⟨.of (fun x => Sum.elim (triple 0 0 (-x)) (triple 0 x 0)) (by rintro _ _ _ _ _ _ (⟨_, _ | _ | _⟩ | ⟨_, _ | _ | _⟩) <;> simp [triple]),
    fun x => by ext (⟨_, _ | _ | _⟩ | ⟨_, _ | _ | _⟩) <;> simp [triple, FreeIntComplex.sign, Cx.arrow, Mat.app_fun_neg],
    by simp +contextual [g, g', Option.forall, triple, ← Pi.neg_def]⟩, isQuasi_of _ (fun m S y h z => ?_) fun m S x _ y h z => ?_⟩ <;>
      simp [g, g', Option.forall, n, forall_and] at h <;> obtain ⟨⟨⟨a₁, -⟩, -⟩, a₂, a₃, a₄, a₅⟩ := h <;>
      simp [funext_iff, Option.forall, FreeIntComplex.sign, triple, forall_and, Cx.arrow, a₁] at z
  · refine ⟨fun i => y (.inr (i, some false)), Cx.mem_cycles.2 ⟨a₄, funext z.2.2.1⟩, Cx.mem_bounds.2
      ⟨Sum.elim (triple (fun i => y (.inr (i, some true))) 0 fun i => y (.inr (i, none))) 0, by simpa [g, g', Option.forall, n, triple, a₃, a₅] using a₂, ?_⟩⟩
    ext (⟨i, _ | _ | _⟩ | ⟨i, _ | _ | _⟩) <;> simp [triple, FreeIntComplex.sign, Cx.arrow, a₁] <;> have := z.2.1 i <;> have := z.2.2.2 i <;> grind
  · exact ⟨_, a₄, funext z.2.2.1⟩

def threeProd : List β → FreeIntComplex
  | [] => point
  | _ :: l => three.mul (threeProd l)

variable (Ω) in
def steps (k : β × Bool ↪ I) : ∀ l : List β, Oper Ω (threeProd l) (Finset I) (Finset I)
  | [] => idle Ω _
  | b :: l => (step Ω fun a => k (b, a)).comp (steps k l)

variable {k : β × Bool ↪ I} {l : List β}

@[simp] theorem steps_corner (a S) : (steps Ω k l).corner a S = S := by
  induction l with
  | nil => rfl
  | cons b l ih => exact ih _

theorem steps_mem (P : Class Ω) (S) : P ((steps Ω k l).sub S) := by
  induction l with
  | nil => exact P.top
  | cons b l ih => exact P.inf (P.right ih) (P.inter fun _ => P.comap (step_mem ..))

theorem steps_map (φ : GaussianFoundations.Hom Ω Ω') : (steps Ω k l).map φ = steps Ω' k l := by
  induction l with
  | nil => exact simpleModuleCube_map φ
  | cons b l ih => exact (map_comp ..).trans (congrArg₂ _ (oper_ext (by simp [step]) fun _ _ => rfl) ih)

theorem isIn_steps {P : J → Class Ω} {f : J → Finset I} {m : Monotone f} (g : (G.comap f m).In P) : (((steps Ω k l).act G).comap f m).In P :=
  (onto (steps Ω k l) f m).isIn_act (fun _ => steps_mem ..) fun n _ j => by simpa using g n j

variable [Ranked Ω]

theorem cl_steps {P : J → Class Ω} {f : J → Finset I} (m : Monotone f) (g : (G.comap f m).In P) {S : Finset I} (e : ∀ a j, k a ∈ f j ↔ k a ∈ S) :
    cl P (((steps Ω k l).act G).comap f m) = if ∀ b ∈ l, k (b, true) ∈ S ↔ k (b, false) ∈ S then
      Triangles.shift.symm^[(l.map fun b => if k (b, true) ∈ S then 0 else 1).sum] (cl P (G.comap f m)) else Triangles.zero := by
  induction l generalizing G with
  | nil => simpa using! ((isoComap (trivialActionIso G) f m).isQuasi.cl_eq g (isIn_steps (k := k) (l := []) g)).symm
  | cons b l ih =>
    have s : (((step Ω fun a => k (b, a)).act G).comap f m).In P := (onto (step Ω _) f m).isIn_act (fun _ => step_mem ..) fun n _ j => g n j
    refine ((isoComap (Oper.compIso _ (steps Ω k l) G) f m).isQuasi.cl_eq (isIn_steps s) (isIn_steps (l := b :: l) g)).symm.trans ?_
    rw [ih s, cl_step m g (p := fun a => k (b, a) ∈ S) fun a => e _]
    by_cases c : k (b, true) ∈ S ↔ k (b, false) ∈ S
    · rw [ite_eq_left c, ← Function.iterate_add_apply, add_comm]; simp [eq_true c]
    · simp [eq_false c, Function.iterate_fixed unshift_zero]

theorem exists_koszul_quasi {G' : Cx Ω (Finset I)} {f : G.Hom G'} (q : f.IsQuasi) (l) : ∃ f : (G.koszul ⊤ l).Hom (G'.koszul ⊤ l), f.IsQuasi := by
  induction l with
  | nil => exact ⟨f, q⟩
  | cons k l ih =>
    obtain ⟨f, q⟩ := ih
    refine ⟨_, Cx.Hom.IsQuasi.coneMap (Cx.arrow ..) (Cx.arrow ..) (a := (f.comap ..).cut ⊤) ?_ (q.comap ..) (by simp [Cx.arrow, Cx.Hom.comap, Cx.Hom.cut])⟩
    exact ⟨fun n S => by simpa [Cx.cycles, Cx.bounds] using! q.surj n (S.erase k), fun n S => by simpa [Cx.cycles, Cx.bounds] using! q.inj n (S.erase k)⟩

theorem exists_steps_quasi (d : l.Nodup) (g : ∀ b ∈ l, ∀ n S, G.sub n (S.erase (k (b, false))) = G.sub n S) :
    ∃ f : G.Hom (((steps Ω k l).act G).koszul ⊤ (l.map fun b => k (b, false))), f.IsQuasi := by
  induction l generalizing G with
  | nil => exact ⟨_, (trivialActionIso G).isQuasi⟩
  | cons b l ih =>
    rw [List.nodup_cons] at d; rw [List.forall_mem_cons] at g
    obtain ⟨_, p⟩ := exists_step_quasi (k := fun a => k (b, a)) (by simp) g.1
    obtain ⟨_, q⟩ := ih (G := (step Ω fun a => k (b, a)).act G) d.2 fun a m n S => by
      ext; simp [g.2 a m, show b ≠ a by grind]
    obtain ⟨_, q⟩ := exists_koszul_quasi q [k (b, false)]
    exact ⟨_, isQuasi_comp (isQuasi_comp p q) (koszulIso (Oper.compIso _ (steps Ω k l) G) ⊤ ((b :: l).map fun b => k (b, false))).isQuasi⟩

end SteinbergForms.Descent.Sample
