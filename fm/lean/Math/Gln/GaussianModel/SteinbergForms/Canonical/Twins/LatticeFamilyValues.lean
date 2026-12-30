import Gln.GaussianModel.SteinbergForms.Canonical.Twins.LengthsAtDepth
import Gln.GaussianModel.SteinbergForms.Canonical.Jets

noncomputable section
namespace SteinbergForms.Canonical.PairedFactors
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling HodgeMetricFramesVote
open Cover.Lengths (Reads value gaussValueMap exists_mat)
open SteinbergRankThree (Bop)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {ι κ : Type} [Finite ι] [Finite κ] {S U : Set Site} {θ : ℝ}
  {H I : Y.Pt → K.Mod ι} {M N : K.Mod ι} {A B : Y.Pt → K.Sub ι} {X : K.Sub ι} {g : Equiv.Perm Site}
set_option linter.unusedSectionVars false

variable (Y) in
structure Fam (U : Set Site) (A : Y.Pt → K.Sub ι) : Prop where
  reads : Reads Y A (value Y A)
  on (y) : On U (A y)

namespace Fam
theorem of (r : Reads Y A X) (o : ∀ y, On U (A y)) : Fam Y U A := ⟨r.value_eq ▸ r, o⟩
theorem mono (a : Fam Y S A) (l : S ⊆ U) : Fam Y U A := ⟨a.reads, fun y => On.mono (a.on y) l⟩
theorem inl (a : Fam Y S A) : Fam Y (S ∪ U) A := a.mono (by simp)
theorem inr (a : Fam Y U A) : Fam Y (S ∪ U) A := a.mono (by simp)
theorem const (o : On U X) (d : Disjoint Y.sites U) : Fam Y U fun _ => X := .of (.const (On.compl o d)) fun _ => o
theorem bot : Fam Y U fun _ => (⊥ : K.Sub ι) := .of .bot fun _ => Class.bot _
theorem inf (a : Fam Y U A) (b : Fam Y U B) : Fam Y U fun y => A y ⊓ B y := .of (a.reads.inf b.reads) fun y => Class.inf _ (a.on y) (b.on y)
theorem sup (a : Fam Y U A) (b : Fam Y U B) : Fam Y U fun y => A y ⊔ B y := .of (a.reads.sup b.reads) fun y => Class.sup _ (a.on y) (b.on y)
protected theorem map (a : Fam Y U A) (f : Mat ι κ) : Fam Y U fun y => (A y).map f := .of (a.reads.map f) fun y => Class.map _ (a.on y)
protected theorem comap (a : Fam Y U A) (f : Mat κ ι) : Fam Y U fun y => (A y).comap f := .of (a.reads.comap f) fun y => Class.comap _ (a.on y)
protected theorem pow {A} (a : Fam Y U A) : Fam Y U fun y => (A y).pow ι := .of a.reads.pow (by have := a.on; sites)

theorem finsetSup {A : κ → Y.Pt → K.Sub ι} {s : Finset κ} (a : ∀ k ∈ s, Fam Y U (A k)) : Fam Y U fun y => s.sup (A · y) := by
  induction s using Finset.cons_induction with
  | empty => exact .bot
  | cons i s _ k => rw [Finset.forall_mem_cons] at a; simpa only [Finset.sup_cons] using a.1.sup (k a.2)

protected theorem pi {A : κ → Y.Pt → K.Sub ι} (a : ∀ k, Fam Y U (A k)) : Fam Y U fun y => .pi (A · y) :=
  .of (.finsetInf (fun k => (a k).reads.comap _) _) (by have o k := (a k).on; sites)

protected theorem perm (a : Fam Y U A) (f : ∀ s ∈ Y.sites, g s = s) : Fam Y (g '' U) fun y => perm g (A y) := .of (a.reads.perm f) fun y => On.image (a.on y) g

theorem old (a : Fam Y U A) : Y.gauss.mean.IsMeanExchangeable A := .of_near fun ε p => by
  let _ := Fintype.ofFinite ι
  obtain ⟨Φ, l⟩ := a.reads _ (half_pos p)
  refine ⟨Φ.sub, ?_, by linarith [dist_nonneg (x := Cover.Lengths.solve Φ) (y := value Y A)]⟩
  have f := Y.gauss.base_graph_of_matrix_mem_ring fun m i => (Φ.f_mem m i).1
  have h := Y.gauss.base_graph_of_matrix_mem_ring fun m i => (Φ.h_mem m i).1
  simp only [toMap_eq] at f h
  unfold Formula.sub Lin.Map.preimage Lin.Map.range Lin.Map.image relPreimage; infer_instance
end Fam

variable (Y) in
def Weighs (H : Y.Pt → K.Mod ι) (M : K.Mod ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (A : _) (X : K.Sub (κ ⊕ ι)), Reads Y A X ∧
  (fun y => (sub (A y)).relImage (ball 0)) = H ∧ (sub X).relImage (ball 0) = M

theorem _root_.SteinbergForms.Cover.Lengths.Reads.weighs (a : Reads Y A X) : Weighs Y (fun y => sub (A y)) (sub X) := by
  have e (X : K.Sub ι) : (sub (X.comap (.snd : Mat (Unit ⊕ ι) ι))).relImage (ball 0) = sub X := by
    ext; simpa [Lin.Sub.Rel] using fun _ => ⟨0, zero_mem _⟩
  exact ⟨Unit, inferInstance, _, _, a.comap .snd, funext fun _ => e _, e _⟩

namespace Weighs

theorem const (l : Lies Y.sitesᶜ M) : Weighs Y (fun _ => M) M :=
  have ⟨_, r⟩ := exists_preservesProductLengths M Y.countable l; ⟨ι, ‹_›, _, _, .const r.on, funext fun _ => r.image, r.image⟩

protected theorem ball (t) : Weighs Y (fun _ => ball t) (ball t : K.Mod ι) := .const (by simp)

protected theorem map (h : Weighs Y H M) (f : Mat ι κ) : Weighs Y (fun y => (H y).map f) (M.map f) := by
  obtain ⟨α, _, A, X, a, rfl, rfl⟩ := h
  have e (X : K.Sub (α ⊕ ι)) : (sub (X.map (.prod (1 : Mat α α) f))).relImage (ball 0) = ((sub X).relImage (ball 0)).map f := by
    ext z; simp only [relImage, Hom.map_map, mem_map, mem_inf, mem_comap]
    constructor
    · rintro ⟨_, ⟨b, v, m, rfl⟩, e⟩; exact ⟨_, ⟨v, ⟨by simpa using b, m⟩, rfl⟩, by simpa using e⟩
    · rintro ⟨_, ⟨v, ⟨b, m⟩, rfl⟩, e⟩; exact ⟨(Mat.prod (1 : Mat α α) f).app v, ⟨by simpa using b, v, m, rfl⟩, by simpa using e⟩
  exact ⟨α, ‹_›, _, _, a.map _, funext fun _ => e _, e _⟩

protected theorem comap (h : Weighs Y H M) (f : Mat κ ι) : Weighs Y (fun y => (H y).comap f) (M.comap f) := by
  obtain ⟨α, _, A, X, a, rfl, rfl⟩ := h
  have e (X : K.Sub (α ⊕ ι)) : (sub (X.comap (.prod (1 : Mat α α) f))).relImage (ball 0) = ((sub X).relImage (ball 0)).comap f := by ext; simp [Lin.Sub.Rel]
  exact ⟨α, ‹_›, _, _, a.comap _, funext fun _ => e _, e _⟩

theorem inf (h : Weighs Y H M) (k : Weighs Y I N) : Weighs Y (fun y => H y ⊓ I y) (M ⊓ N) := by
  obtain ⟨α, _, A, X, a, rfl, rfl⟩ := h
  obtain ⟨β, _, B, Z, b, rfl, rfl⟩ := k
  have e (X : K.Sub (α ⊕ ι)) (Z : K.Sub (β ⊕ ι)) : (sub (X.comap (.prod .fst 1) ⊓ Z.comap (.prod .snd 1))).relImage (ball 0) =
      (sub X).relImage (ball 0) ⊓ (sub Z).relImage (ball 0) := by
    ext; rw [← ball_prod]; simp only [mem_relImage, mem_inf]
    exact ⟨fun ⟨v, m, r⟩ => ⟨⟨_, m.1, by simp_all [Lin.Sub.Rel]⟩, _, m.2, by simp_all [Lin.Sub.Rel]⟩,
      fun ⟨⟨u, a, r⟩, v, b, s⟩ => ⟨Sum.elim u v, by simp [-ball_prod, a, b], by simp_all [Lin.Sub.Rel]⟩⟩
  exact ⟨_, inferInstance, _, _, (a.comap _).inf (b.comap _), funext fun _ => e _ _, e _ _⟩

theorem sup (h : Weighs Y H M) (k : Weighs Y I N) : Weighs Y (fun y => H y ⊔ I y) (M ⊔ N) := by
  simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (k.comap _)).map _

theorem finsetSup {α : Type} {H : α → _} {M : α → K.Mod ι} (h : ∀ i, Weighs Y (H i) (M i)) (s : Finset α) : Weighs Y (fun y => s.sup (H · y)) (s.sup M) := by
  induction s using Finset.cons_induction with
  | empty => exact .const (Class.bot _)
  | cons i s _ k => simpa using (h i).sup k

theorem act {f : Y.Pt → K.Map ι κ} {φ : K.Map ι κ} (h : Weighs Y H M) (r : Reads Y (fun y => (f y).graph) φ.graph) :
    Weighs Y (fun y => (f y).act (H y)) (φ.act M) := by
  simp only [act_eq_relImage]; exact ((h.comap _).inf r.weighs).map _

theorem weighs_preact {f : Y.Pt → K.Map κ ι} {φ : K.Map κ ι} (h : Weighs Y H M) (r : Reads Y (fun y => (f y).graph) φ.graph) :
    Weighs Y (fun y => (f y).submodulePreimage (H y)) (φ.submodulePreimage M) := by
  simp only [preact_eq_relPreimage]; exact ((h.comap _).inf r.weighs).map _

variable (h : Weighs Y H M) (k : Weighs Y I N) (p : 0 < θ) (E : Filling.Divisor n)
include k p

theorem colength : dep θ ((sub (Y.gauss.jets E)).right ι) (N.left _) = rk (Y.frame E) * Y.gauss.mean fun y => dep θ ⊤ (I y) := by
  obtain ⟨α, _, A, X, a, e₁, e₂⟩ := k.act (f := fun _ => scalarMap (-θ)) (φ := scalarMap (-θ)) (.const (by simp))
  have e {X : K.Sub (α ⊕ ι)} {N} (e : (sub X).relImage (ball 0) = (scalarMap (-θ)).act N) : ball θ ⊔ N = (ball θ ⊔ sub X).comap .inr := by
    obtain rfl : (sub X).relImage (ball θ) = N := by simpa using congr(twist θ $e)
    ext z; rw [← ball_prod]; simp only [relImage, mem_sup, mem_comap, mem_map, mem_inf]
    refine ⟨fun ⟨u, a, _, ⟨v, ⟨b, m⟩, rfl⟩, e⟩ => ⟨Sum.elim (-Mat.fst.app v) u, mem_prod.2 ⟨neg_mem b, a⟩, v, m, by ext (_ | _) <;> simp [← e]⟩,
      fun ⟨u, a, v, m, e⟩ => ⟨_, (mem_prod.1 a).2, _, ⟨v, ⟨?_, m⟩, rfl⟩, funext fun i => by simpa using congrFun e (.inr i)⟩⟩
    convert neg_mem (mem_prod.1 a).1; ext i; simpa [eq_neg_iff_add_eq_zero, add_comm] using congrFun e (.inl i)
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite (α ⊕ ι)
  obtain ⟨g, m, g₁, g₂⟩ := exists_mat (Y := Y) (.inr : Mat ι (α ⊕ ι))
  have q := (len_jets a m (by simp [g₁]) E p).2
  have i := map_ball_le (K := K) (.inr : Mat ι (α ⊕ ι)) 0
  have b : ((Lin.Map.ofMat (.inr : Mat ι (α ⊕ ι))).left _).act ((lat (Y.gauss.jets E)).right ι) ≤ ball 0 := by
    grw [lat_le_ball, ball_right, ← ball_left, ValuedField.act_left, act_ofMat, i, ball_left]
  simp only [g₁, g₂, act_ofMat, inf_eq_left.2 i] at q
  refine .trans ?_ (q.trans (congrArg _ (Weight.congr _ fun y => ?_)))
  · rw [len_image _ _ _, dep, ← ball_left θ, ← left_sup, e e₂, ← ball_left θ, Lax.map_left, ← left_sup]
    congr 1
    · rw [← lat_right, lat]; simp
    · ext; simp [mem_preact]
  · rw [len_map _ _ _, dep, top_inf_eq, e (congrFun e₁ y)]

include h in
theorem dep_jets : dep θ ((sub (Y.gauss.jets E)).right ι ⊓ (ball θ ⊔ M).left _) (N.left _) = rk (Y.frame E) * Y.gauss.mean fun y => dep θ (H y) (I y) := by
  have := (((Weighs.ball θ).sup h).inf ((Weighs.ball θ).sup k)).colength p E
  simp only [left_inf, left_sup, ball_left, dep_inf, h.colength p, top_inf_eq, dep_ball_sup p.le] at this ⊢
  rw [Weight.map_add] at this; linarith

include h in
theorem dep_le {S} (a : S ≤ (sub (Y.gauss.jets E)).right ι) (b : S ≤ M.left _) :
    dep θ S (N.left _) ≤ rk (Y.frame E) * Y.gauss.mean fun y => dep θ (H y) (I y) :=
  h.dep_jets k p E ▸ dep_mono (le_inf a (b.trans (by gcongr; simp))) le_rfl

theorem dep_const (i : M ≤ ball 0) (l : Lies Y.sitesᶜ M) :
    dep θ (M ⊡ lat (Y.gauss.jets E)) (N.left _) = rk (Y.frame E) * Y.gauss.mean fun y => dep θ M (I y) := by
  have o : On Y.sites (Y.gauss.jets E) := (FilledFibreForms.Rep.jets Y.gauss E).on_space
  refine ((const l).dep_le k p E ?_ ?_).antisymm ?_
  · rw [product_lat]; exact inf_le_right
  · rw [product_lat]; exact inf_le_left
  · rw [← (const l).dep_jets k p E, inf_comm, ← tens, ← product_lat, sup_product, ← dep_ball_sup (M := M ⊡ _) p.le]
    gcongr; grw [ball_product, lat_le_ball]; simp

end Weighs
end SteinbergForms.Canonical.PairedFactors
