import Gln.GaussianModel.Ramanujan.LengthCategory.ModuleEmbedding
import Gln.GaussianModel.Ramanujan.LengthCategory.Basic
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import Gln.GaussianModel.Foundations.Ultralimits.Basic

noncomputable section
namespace RamanujanBound
open CategoryTheory Limits GaussianFoundations
open GaussianFoundations.Laurent (Op)

attribute [local instance] Abelian.hasFiniteBiproducts

namespace OfObject

variable {D : Type} [SmallCategory D] [Abelian D] {Y Z T : D} {ι κ : Type} [Finite ι] [Finite κ]

abbrev El (Z : D) : Type := (elements ℤ D).obj Z

def ap : (Z ⟶ T) →+ El Z →+ El T := .mk' (fun f => ((elements ℤ D).map f).hom.toAddMonoidHom) fun _ _ => by ext; simp

@[simp] theorem ap_ap (f : Y ⟶ Z) (g : Z ⟶ T) (x) : ap g (ap f x) = ap (f ≫ g) x := by simp [ap]
@[simp] theorem ap_id (x : El Z) : ap (𝟙 Z) x = x := by simp [ap]

theorem ap_exact {S : ShortComplex D} (h : S.Exact) (x) : ap S.g x = 0 ↔ ∃ y, ap S.f y = x := (exact_iff_elements (elements ℤ D) S).1 h x

theorem range_le_iff (f : Y ⟶ T) (g : Z ⟶ T) : (∀ y, ∃ z, ap g z = ap f y) ↔ f ≫ cokernel.π g = 0 := by
  simp only [← fun x => ap_exact (ShortComplex.exact_cokernel g) x, ap_ap]
  exact ⟨fun h => hom_ext_elements (elements ℤ D) fun x => (h x).trans (by simp), by simp +contextual⟩

def ev (f : ι → (Z ⟶ Y)) : El Z →+ ι → El Y := AddMonoidHom.pi fun i => ap (f i)

omit [Finite ι] in
theorem ev_comp (k : T ⟶ Z) (f : ι → (Z ⟶ Y)) (t) : ev (k ≫ f ·) t = ev f (ap k t) := funext fun _ => (ap_ap ..).symm

omit [Finite ι] [Finite κ] in
theorem ev_app (m : Mat ι κ) (f : ι → (Z ⟶ Y)) (z) : ev (m.app f) z = m.app (ev f z) := (funext (m.app_natural (ap.flip z) f)).symm

theorem ev_bijective : Function.Bijective (ev (biproduct.π fun _ : ι => Y)) := by
  classical
  have := Fintype.ofFinite ι
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => ∑ i, ap (biproduct.ι (fun _ => Y) i) (x i), fun z => ?_, fun x => funext fun i => ?_⟩
  · simpa [-biproduct.total, ev] using congr(ap $(biproduct.total (f := fun _ : ι => Y)) z)
  · simp [ev, biproduct.ι_π, apply_ite ap, DFunLike.ite_apply]

theorem ev_eq (f : ι → (Z ⟶ Y)) (z) : ev f z = ev (biproduct.π _) (ap (biproduct.lift f) z) := by simp [← ev_comp]

theorem ev_eq_iff {f : ι → (Z ⟶ Y)} {g : ι → (T ⟶ Y)} {z t} : ev f z = ev g t ↔ ap (biproduct.lift f) z = ap (biproduct.lift g) t := by
  rw [ev_eq f, ev_eq g, ev_bijective.1.eq_iff]

theorem ev_eq_zero {f : ι → (Z ⟶ Y)} {z} : ev f z = 0 ↔ ∃ k, ap (kernel.ι (biproduct.lift f)) k = z := by
  rw [ev_eq, map_eq_zero_iff _ ev_bijective.1]; exact ap_exact (ShortComplex.exact_kernel _) z

theorem exists_pullback (f : ι → (Z ⟶ Y)) (g : ι → (T ⟶ Y)) : ∃ (P : D) (a : P ⟶ Z), ∀ z, (∃ t, ev g t = ev f z) ↔ ∃ x, ap a x = z := by
  have e (x) : ev (fun i => biprod.snd ≫ g i - biprod.fst ≫ f i) x = 0 ↔ ev g (ap biprod.snd x) = ev f (ap biprod.fst x) := by
    simp [ev, funext_iff, sub_eq_zero]
  simp only [ev_eq_zero] at e
  refine ⟨_, kernel.ι (biproduct.lift fun i => biprod.snd ≫ g i - biprod.fst ≫ f i) ≫ biprod.fst, fun z => ⟨fun ⟨t, h⟩ => ?_, ?_⟩⟩
  · exact ((e (ap biprod.inl z + ap biprod.inr t)).2 (by simpa)).imp fun k h => by rw [← ap_ap, h]; simp
  · rintro ⟨k, rfl⟩; rw [← ap_ap]; exact ⟨_, (e _).1 ⟨k, rfl⟩⟩

theorem range_and {α β γ : Type} {f : β → γ} {a : α → β} {p : γ → Prop} (h : ∀ z, p (f z) ↔ ∃ t, a t = z) (x) : (∃ z, f z = x) ∧ p x ↔ ∃ t, f (a t) = x :=
  ⟨fun ⟨⟨z, e⟩, m⟩ => ((h z).1 (e ▸ m)).imp fun _ k => (congrArg f k).trans e, fun ⟨t, e⟩ => ⟨⟨_, e⟩, e ▸ (h _).2 ⟨t, rfl⟩⟩⟩

variable (Y) in
abbrev lin : Lin where
  M := El Y
  IsSub {ι} A := ∃ (Z : D) (f : ι → (Z ⟶ Y)), ∀ x, x ∈ A ↔ ∃ z, ev f z = x
  top := ⟨_, _, fun x => iff_of_true trivial (ev_bijective.2 x)⟩
  inf := fun ⟨_, f, h⟩ ⟨_, g, k⟩ => let ⟨_, a, e⟩ := exists_pullback f g; ⟨_, (a ≫ f ·), fun x => by
    simp only [AddSubgroup.mem_inf, h, k, ev_comp]; exact range_and (p := fun x => ∃ t, ev g t = x) e x⟩
  map m _ := fun ⟨_, f, h⟩ => ⟨_, m.app f, by simp [h, ev_app]⟩
  comap m _ := fun ⟨_, g, h⟩ => let ⟨_, a, e⟩ := exists_pullback (m.app (biproduct.π fun _ => Y)) g; ⟨_, (a ≫ biproduct.π _ ·), fun x => by
    obtain ⟨z, rfl⟩ := ev_bijective.2 x
    simpa only [AddSubgroup.mem_comap, h, ev_comp, ev_app, ev_bijective.1.eq_iff] using e z⟩

def Spans (f : ι → (Z ⟶ Y)) (X : (lin Y).Sub ι) : Prop := ∀ x, x ∈ X ↔ ∃ z, ev f z = x

omit [Finite ι] in
theorem exists_spans (X : (lin Y).Sub ι) : ∃ (Z : D) (f : ι → (Z ⟶ Y)), Spans f X := X.isSub

theorem Spans.le_iff {f : ι → (Z ⟶ Y)} {g : ι → (T ⟶ Y)} {X X'} (h : Spans f X) (k : Spans g X') :
    X ≤ X' ↔ biproduct.lift f ≫ cokernel.π (biproduct.lift g) = 0 := by
  simp [← range_le_iff, SetLike.le_def, h _, k _, ev_eq_iff]

def op (x : Y ⟶ Y) : Op (lin Y) := ⟨ap x, ⟨(ev (Sum.elim (fun _ => 𝟙 Y) fun _ => x)).range, _, _, fun _ => .rfl⟩, fun v w =>
  Iff.trans (b := ap x (v ()) = w ()) (by simp [Lin.Sub.Rel, ev, funext_iff, Unique.forall_iff]) ⟨fun h => funext fun _ => h, (congrFun · ())⟩⟩

@[simp] theorem op_apply (x : Y ⟶ Y) (a) : op x a = ap x a := rfl

variable [Length D]

theorem rank_le {f : Y ⟶ T} {g : Z ⟶ T} (h : f ≫ cokernel.π g = 0) : rank f ≤ rank g ∧ (rank g ≤ rank f → g ≫ cokernel.π f = 0) := by
  have := len_le_of_epi (cokernel.desc f _ h)
  refine ⟨by simp only [len_cokernel] at this; linarith, fun l => ?_⟩
  have := isIso_of_epi_of_len_le (cokernel.desc f _ h) (by simp only [len_cokernel]; linarith)
  simp [← cancel_mono (cokernel.desc f _ h)]

def size (X : (lin Y).Sub ι) : ℝ := rank (biproduct.lift (exists_spans X).choose_spec.choose)

theorem Spans.size_eq {f : ι → (Z ⟶ Y)} {X} (h : Spans f X) : size X = rank (biproduct.lift f) :=
  have k := (exists_spans X).choose_spec.choose_spec
  (rank_le ((k.le_iff h).1 le_rfl)).1.antisymm (rank_le ((h.le_iff k).1 le_rfl)).1

theorem size_unit (f : Z ⟶ Y) {X : (lin Y).Sub Unit} (h : ∀ x, x ∈ X ↔ ∃ z, ap f z = x ()) : size X = rank f := by
  have : Mono (biproduct.π (fun _ : Unit => Y) ()) := ⟨fun _ _ e => biproduct.hom_ext _ _ fun _ => e⟩
  rw [Spans.size_eq (f := fun _ => f) (by simp [Spans, h, ev, Laurent.unit_fun_eq]), ← rank_comp_mono _ (biproduct.π (fun _ : Unit => Y) ())]
  exact congrArg rank (biproduct.lift_π (fun _ : Unit => f) ())

abbrev ranked (p : 0 < len Y) : Ranked (lin Y) := .of (size · / len Y) (by simp [size_unit (𝟙 Y), p.ne'])
  (fun m X => by
    obtain ⟨Z, f, h⟩ := exists_spans X
    have e : biproduct.lift f ≫ biproduct.lift (m.app (biproduct.π _)) = biproduct.lift (m.app f) := by
      ext k; simpa [Preadditive.leftComp] using (m.app_natural (Preadditive.leftComp Y (biproduct.lift f)) (biproduct.π _) k).symm
    have := rank_comp_eq (biproduct.lift f) (biproduct.lift (m.app (biproduct.π _)))
    rw [e] at this
    rw [h.size_eq, Spans.size_eq (f := m.app f) (X := X.map m) (by simp [Spans, h _, ev_app]),
      Spans.size_eq (f := (kernel.ι (biproduct.lift (m.app f)) ≫ f ·)), this, ← add_div]
    · rw [show biproduct.lift (kernel.ι (biproduct.lift (m.app f)) ≫ f ·) = kernel.ι _ ≫ biproduct.lift f by ext; simp]; simp
    have z (z) := ev_app m f z ▸ ev_eq_zero (f := m.app f) (z := z)
    simp only [Spans, Lin.Sub.mem_inf, Lin.Sub.mem_comap, Lin.Sub.mem_bot, h _, ev_comp]; exact range_and (p := (m.app · = 0)) z)
  fun {_} _ X X' l => by
    obtain ⟨_, f, h⟩ := exists_spans X; obtain ⟨_, g, k⟩ := exists_spans X'
    refine div_lt_div_of_pos_right ?_ p
    rw [h.size_eq, k.size_eq]
    exact not_le.1 fun n => l.not_ge ((k.le_iff h).2 ((rank_le ((h.le_iff k).1 l.le)).2 n))

def hom : End Y →+* Op (lin Y) :=
  .mk' ⟨⟨op, Op.ext ap_id⟩, fun x y => Op.ext fun a => (ap_ap y x a).symm⟩ fun x y => Op.ext fun a => congr($(ap.map_add x y) a)

theorem size_sup {n : ℕ} (x : Fin n → (Y ⟶ Y)) : size (Finset.univ.sup fun i => (op (x i)).range) = rank (biproduct.desc x) := by
  refine size_unit _ fun v => ⟨fun m => ?_, fun ⟨z, e⟩ => ?_⟩
  · let X : (lin Y).Sub Unit := ⟨(ev fun _ => biproduct.desc x).range, _, _, fun _ => AddMonoidHom.mem_range⟩
    have l (i) : (op (x i)).range ≤ X := fun w m => (Op.mem_range.1 m).elim fun a e =>
      AddMonoidHom.mem_range.2 ⟨ap (biproduct.ι (fun _ => Y) i) a, funext fun _ => by simpa [ev] using (op_apply ..).symm.trans e⟩
    exact (AddMonoidHom.mem_range.1 (Finset.sup_le (fun i _ => l i) m)).imp fun _ e => congrFun e ()
  rw [show v = ∑ i, fun _ => ap (x i) (ap (biproduct.π _ i) z) by ext; simp [← e, biproduct.desc_eq]]
  exact sum_mem fun i m => Finset.le_sup (f := fun i => (op (x i)).range) m (Op.mem_range.2 ⟨_, op_apply ..⟩)

end OfObject

open OfObject in
theorem exists_lin_of_object {D : Type} [SmallCategory D] [Abelian D] [Length D] {Y : D} (p : 0 < len Y) : ∃ (N : Lin) (_ : Ranked N) (φ : End Y →+* Op N),
    ∀ {n} (x : Fin n → (Y ⟶ Y)), rk (Finset.univ.sup fun i => (φ (x i)).range) = rank (biproduct.desc x) / len Y :=
  ⟨lin Y, ranked p, hom, fun x => .trans (dite_eq_left (c := Finite Unit) inferInstance) (congrArg (· / len Y) (size_sup x))⟩

end RamanujanBound
