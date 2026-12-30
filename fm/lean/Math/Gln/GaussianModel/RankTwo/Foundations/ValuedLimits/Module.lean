import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.IntegralImage

noncomputable section
namespace RankTwoForms.Prevaluation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Topology Maass.Reduction.ValuationRanks.Valuations
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap ker map_mono comap_mono
open Maass.Adic (Scalars)
open Lin.Map (ofMat)

variable {L : Lin} {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {s t : ℝ} {a a' : L.Map μ ι} {R : L.Sub (κ ⊕ ι)}

def col : (ι → L.Map Unit Unit) ≃+ L.Map Unit ι where
  toFun x := (ofMat (.pull (·, ()))).comp (.tuple x)
  invFun a i := (coord i).comp a
  left_inv x := by ext; simp [coord]
  right_inv a := by ext; simp [coord]
  map_add' x y := by ext; simp

theorem col_apply (x : ι → L.Map Unit Unit) (u) : col x u = fun i => x i u () := by simp [col]

theorem col_app (f : Mat ι κ) (x : ι → L.Map Unit Unit) : col (f.app x) = (ofMat f).comp (col x) := by
  ext u k; simp only [col_apply, Lin.Map.comp_apply, Lin.Map.ofMat_apply]; exact (f.app_natural (AddMonoidHom.mk' (fun a : L.Map Unit Unit => a u ()) (by simp)) x k).symm

theorem exists_pair (c : L.Map μ (κ ⊕ ι)) : ∃ (u : L.Map μ κ) (a : L.Map μ ι), u.pair a = c :=
  ⟨(ofMat .fst).comp c, (ofMat .snd).comp c, by ext u (i | i) <;> simp⟩

@[simp] theorem fst_comp_pair (u : L.Map μ κ) : (ofMat .fst).comp (u.pair a) = u := by ext; simp
@[simp] theorem snd_comp_pair (u : L.Map μ κ) : (ofMat .snd).comp (u.pair a) = a := by ext; simp

variable [Tensor L] (ϖ : Prevaluation L)

def Via (R : L.Sub (κ ⊕ ι)) (a : L.Map μ ι) : Prop := ∃ u : L.Map μ κ, ϖ.Integral u ∧ ∀ w, R.Rel (u w) (a w)

variable {ϖ}

theorem Via.zero : ϖ.Via R (0 : L.Map μ ι) := ⟨0, by simp⟩
theorem Via.add : ϖ.Via R a → ϖ.Via R a' → ϖ.Via R (a + a') := fun ⟨_, i, h⟩ ⟨_, j, k⟩ => ⟨_, i.add j, fun w => (h w).add (k w)⟩
theorem Via.neg : ϖ.Via R a → ϖ.Via R (-a) := fun ⟨_, i, h⟩ => ⟨_, i.neg, fun w => (h w).neg⟩
theorem Via.comp {b : L.Map ν μ} : ϖ.Via R a → ϖ.Integral b → ϖ.Via R (a.comp b) := fun ⟨_, i, h⟩ j => ⟨_, i.comp j, fun _ => h _⟩

theorem via_inf {S : L.Sub (ν ⊕ ι)} : ϖ.Via (R.comap (.prod .fst 1) ⊓ S.comap (.prod .snd 1)) a ↔ ϖ.Via R a ∧ ϖ.Via S a :=
  ⟨fun ⟨_, i, h⟩ => ⟨⟨_, (Integral.ofMat .fst).comp i, by simp_all⟩, _, (Integral.ofMat .snd).comp i, by simp_all⟩,
    fun ⟨⟨_, i, h⟩, _, j, k⟩ => ⟨_, i.pair j, by simp [h, k]⟩⟩

theorem via_comap {f : Mat ν ι} {a : L.Map μ ν} : ϖ.Via (R.comap (.prod (1 : Mat κ κ) f)) a ↔ ϖ.Via R ((ofMat f).comp a) := by simp [Via]

variable [Complete L]

theorem via_map {f : Mat ι ν} {a : L.Map μ ν} : ϖ.Via (R.map (.prod (1 : Mat κ κ) f)) a ↔ ∃ b, ϖ.Via R b ∧ (ofMat f).comp b = a := by
  refine ⟨fun ⟨u, i, h⟩ => ?_, fun ⟨b, ⟨u, i, h⟩, e⟩ => ⟨u, i, fun w => ⟨_, h w, by simp [← e]⟩⟩⟩
  obtain ⟨c, m, e⟩ := ϖ.exists_lift (a := u.pair a) (X := R) (f := .prod 1 f) fun w => Lin.Map.pair_apply u a w ▸ h w
  obtain ⟨u', b, rfl⟩ := exists_pair c
  have k (w) : u' w = u w ∧ f.app (b w) = a w := by simpa [Sum.elim_eq_iff] using congr($e w)
  exact ⟨b, ⟨u, i, fun w => by simpa [k, Lin.Sub.Rel] using m w⟩, Lin.Map.ext fun w => (k w).2⟩

variable (ϖ)

def lin : Lin where
  M := L.Map Unit Unit
  IsSub {ι} Y := ∃ (_ : Finite ι) (κ : Type) (_ : Finite κ) (R : L.Sub (κ ⊕ ι)), ∀ x, x ∈ Y ↔ ϖ.Via R (col x)
  top := ⟨‹_›, Unit, inferInstance, ⊤, fun _ => iff_of_true trivial ⟨0, .zero, fun _ => trivial⟩⟩
  inf := fun ⟨_, _, _, R, h⟩ ⟨_, _, _, S, k⟩ => ⟨‹_›, _, inferInstance, _, fun x => ((h x).and (k x)).trans via_inf.symm⟩
  map f _ := fun ⟨_, κ, _, R, h⟩ => ⟨‹_›, κ, ‹_›, R.map (.prod 1 f), fun x => by simp [via_map, col.surjective.exists, ← col_app, h]⟩
  comap f _ := fun ⟨_, κ, _, R, h⟩ => ⟨‹_›, κ, ‹_›, R.comap (.prod 1 f), fun x => by simp [via_comap, col_app, h]⟩

abbrev Mod (ι : Type) := ϖ.lin.Sub ι

def via (R : L.Sub (κ ⊕ ι)) : ϖ.Mod ι :=
  let Y : AddSubgroup (L.Map Unit ι) := ⟨⟨⟨{a | ϖ.Via R a}, Via.add⟩, Via.zero⟩, Via.neg⟩
  ⟨Y.comap col.toAddMonoidHom, ‹_›, κ, ‹_›, R, fun _ => .rfl⟩

variable {ϖ} {Y Z : ϖ.Mod ι}

theorem exists_via (Y : ϖ.Mod ι) : ∃ (κ : Type) (_ : Finite κ) (R : L.Sub (κ ⊕ ι)), ϖ.via R = Y :=
  let ⟨_, κ, _, R, h⟩ := Y.isSub; ⟨κ, ‹_›, R, Lin.Sub.ext fun x => (h x).symm⟩

def Has (Y : ϖ.Mod ι) (a : L.Map μ ι) : Prop := ∀ k, Y.group.carrier (col.symm (a.comp (axis k)))

theorem has_via : Has (ϖ.via R) a ↔ ϖ.Via R a := by
  change (∀ k, ϖ.Via R (col (col.symm _))) ↔ _
  simp only [AddEquiv.apply_symm_apply]
  have := Fintype.ofFinite μ
  exact ⟨fun h => sum_axis a ▸ Finset.sum_induction _ _ (fun _ _ => Via.add) .zero fun k _ => (h k).comp (.ofMat _), fun h k => h.comp (.ofMat _)⟩

theorem mem_iff_has {x : ι → ϖ.lin.M} : x ∈ Y ↔ Has Y (col (L := L) x) := by obtain ⟨_, _, R, rfl⟩ := exists_via Y; exact has_via.symm

theorem Has.mono (h : Has Y a) (l : Y ≤ Z) : Has Z a := fun k => l (h k)
theorem le_of_has (h : ∀ a : L.Map Unit ι, Has Y a → Has Z a) : Y ≤ Z := fun _ m => mem_iff_has.2 (h _ (mem_iff_has.1 m))
theorem has_ext (h : ∀ a : L.Map Unit ι, Has Y a ↔ Has Z a) : Y = Z := (le_of_has fun a => (h a).1).antisymm (le_of_has fun a => (h a).2)

theorem Has.comp {b : L.Map ν μ} (h : Has Y a) (i : ϖ.Integral b) : Has Y (a.comp b) := by
  obtain ⟨_, _, R, rfl⟩ := exists_via Y; exact has_via.2 ((has_via.1 h).comp i)

theorem inf_via (S : L.Sub (ν ⊕ ι)) : ϖ.via R ⊓ ϖ.via S = ϖ.via (R.comap (.prod .fst 1) ⊓ S.comap (.prod .snd 1)) := Lin.Sub.ext fun _ => via_inf.symm

theorem comap_via (f : Mat ν ι) : (ϖ.via R).comap f = ϖ.via (R.comap (.prod (1 : Mat κ κ) f)) := Lin.Sub.ext fun (x : ν → L.Map Unit Unit) =>
  show ϖ.Via R (col (f.app x)) ↔ ϖ.Via _ (col x) by rw [via_comap, col_app]

theorem map_via (f : Mat ι ν) : (ϖ.via R).map f = ϖ.via (R.map (.prod (1 : Mat κ κ) f)) := Lin.Sub.ext fun (x : ν → L.Map Unit Unit) =>
  show (∃ y : ι → L.Map Unit Unit, ϖ.Via R (col y) ∧ f.app y = x) ↔ ϖ.Via _ (col x) by simp [via_map, col.surjective.exists, ← col_app]

@[simp] theorem has_top : Has (⊤ : ϖ.Mod ι) a := fun _ => trivial
@[simp] theorem has_inf : Has (Y ⊓ Z) a ↔ Has Y a ∧ Has Z a := forall_and

@[simp] theorem has_comap {f : Mat ι κ} {Y : ϖ.Mod κ} : Has (Y.comap f) a ↔ Has Y ((ofMat f).comp a) := by
  obtain ⟨_, _, R, rfl⟩ := exists_via Y; simp only [comap_via, has_via, via_comap]

@[simp] theorem has_map {f : Mat κ ι} {Y : ϖ.Mod κ} : Has (Y.map f) a ↔ ∃ b, Has Y b ∧ (ofMat f).comp b = a := by
  obtain ⟨_, _, R, rfl⟩ := exists_via Y; simp only [map_via, has_via, via_map]

omit [Tensor L] [Complete L] in
private theorem exists_iff_pair {p : L.Map μ (κ ⊕ ι) → Prop} : (∃ c, p c) ↔ ∃ (u : L.Map μ κ) (a : _), p (u.pair a) :=
  ⟨fun ⟨c, h⟩ => let ⟨u, a, e⟩ := exists_pair c; ⟨u, a, e ▸ h⟩, fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

theorem has_sup : Has (Y ⊔ Z) a ↔ ∃ b c, (Has Y b ∧ Has Z c) ∧ b + c = a := by
  simp [Lin.Sub.sup_eq_map, Lin.Sub.prod, exists_iff_pair, Lin.Map.add_eq]

@[simp] theorem has_relImage {N : ϖ.Mod (κ ⊕ ι)} {Y} : Has (N.relImage Y) a ↔ ∃ b : L.Map μ κ, Has Y b ∧ Has N (b.pair a) := by simp [relImage, exists_iff_pair]

@[simp] theorem has_relPreimage {N : ϖ.Mod (ι ⊕ κ)} {Y} : Has (N.relPreimage Y) a ↔ ∃ b : L.Map μ κ, Has Y b ∧ Has N (a.pair b) := by
  simp [relPreimage, exists_iff_pair]

private theorem has_snd {X : L.Sub ι} : Has (ϖ.via (X.comap (.snd : Mat (ι ⊕ ι) ι))) a ↔ ∀ w, a w ∈ X := by
  simp [has_via, Via, show ∃ u : L.Map μ ι, ϖ.Integral u from ⟨0, .zero⟩]

variable (ϖ)

@[irreducible] def sub : Hom L ϖ.lin := .mk' (fun {ι} _ X => ϖ.via (X.comap (.snd : Mat (ι ⊕ ι) ι)))
  (fun _ _ => has_ext fun _ => by simp [has_snd, forall_and])
  (fun f X => has_ext fun a => by
    simp only [has_snd, has_map]; exact ⟨ϖ.exists_lift, fun ⟨b, m, e⟩ w => ⟨_, m w, congr($e w)⟩⟩)
  fun _ _ => has_ext fun _ => by simp [has_snd]

def plain : ϖ.Mod ι := ϖ.via (1 : L.Map ι ι).graph

abbrev act (f : L.Map ι κ) : ϖ.lin.Map ι κ := ϖ.sub.onMap f

abbrev cols (f : L.Map κ ι) : ϖ.Mod ι := (ϖ.act f).image ϖ.plain

variable {ϖ}

@[simp] theorem has_sub {X : L.Sub ι} : Has (ϖ.sub X) a ↔ ∀ w, a w ∈ X := by unfold sub; exact has_snd
@[simp] theorem has_plain : Has ϖ.plain a ↔ ϖ.Integral a := by simp [plain, has_via, Via, ← Lin.Map.ext_iff]

@[simp] theorem has_image {f : L.Map κ ι} {Y} : Has ((ϖ.act f).image Y) a ↔ ∃ b, Has Y b ∧ f.comp b = a := by
  rw [Lin.Map.image, ← Hom.map_graph]; simp [-Hom.map_graph, Lin.Map.mem_graph, Lin.Map.ext_iff]

@[simp] theorem has_preimage {f : L.Map ι κ} {Y} : Has ((ϖ.act f).preimage Y) a ↔ Has Y (f.comp a) := by
  have (b : L.Map μ κ) : (∀ w, f (a w) = b w) ↔ f.comp a = b := by simp [Lin.Map.ext_iff]
  rw [Lin.Map.preimage, ← Hom.map_graph]; simp [-Hom.map_graph, Lin.Map.mem_graph, this]

theorem relImage_plain : (ϖ.sub R).relImage ϖ.plain = ϖ.via R := has_ext fun _ => by simp [has_via, Via, Lin.Sub.Rel]
theorem has_cols : Has (ϖ.cols a) a := has_image.2 ⟨1, by simp⟩

theorem cols_le : ϖ.cols a ≤ Y ↔ Has Y a :=
  ⟨has_cols.mono, fun h => le_of_has fun b m => by obtain ⟨u, i, rfl⟩ := has_image.1 m; exact h.comp (has_plain.1 i)⟩

theorem exists_generator (Y : ϖ.Mod ι) : ∃ (a : L.Map ι ι) (X : L.Sub ι), ϖ.cols a ⊔ ϖ.sub X = Y := by
  obtain ⟨κ, _, R, rfl⟩ := exists_via Y
  obtain ⟨b, h⟩ := ϖ.exists_section R
  have p := ϖ.isProj (R.map .fst); generalize ϖ.proj (R.map .fst) = e at p
  obtain ⟨i, q, hi, hq, k⟩ := ϖ.exists_square (b.comp e)
  refine ⟨(b.comp e).comp i, R.comap .inr, le_antisymm (sup_le ?_ (le_of_has fun a m => ?_)) (le_of_has fun a m => ?_)⟩
  · exact cols_le.2 (has_via.2 ⟨_, .comp p.pol hi, fun w => (mem_map_fst.1 (p.mem _)).elim (h _)⟩)
  · exact has_via.2 ⟨0, .zero, fun w => mem_comap_inr.1 (has_sub.1 m w)⟩
  obtain ⟨u, hu, m⟩ := has_via.1 m
  refine has_sup.2 ⟨b.comp u, a - b.comp u, ⟨has_image.2 ⟨_, has_plain.2 (hq.comp hu), Lin.Map.ext fun w => ?_⟩, has_sub.2 fun w => ?_⟩, by simp⟩
  · exact (k _).trans (congrArg b (p.fix (mem_map_fst.2 ⟨_, m w⟩)))
  · exact mem_comap_inr.2 (by simpa using (m w).sub (h _ _ (m w)))

end RankTwoForms.Prevaluation
