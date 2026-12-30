import Gln.GaussianModel.Varieties.Descent.SubspaceProblems
import Gln.GaussianModel.Varieties.Descent.FunctorExactness
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent
open GaussianFoundations (Site)
variable {F F' R ν : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] {S : Blocks} {γ : Germs F R} {γ' : Germs F' R}
  {K : Smoother R S} {v w : Window R S γ.n} {A : Arm γ K v} {E : Extension γ γ'} {T : Set Site} {X X' Y : Submodule (UltraPower R γ'.filter) (UltraPower R γ'.filter)}
local notation "𝕌" => UltraPower R γ.filter
local notation "𝕍" => UltraPower R γ'.filter

theorem IsRat.inf_sup {N : Type} [OpField N] {φ : F →ₒ N} {Z D D' M M' : Submodule N N} [Module.Finite N D] [Module.Finite N D'] [Module.Finite N M] [Module.Finite N M']
    (h : IsRat φ Z) (l : Z ≤ D ⊓ D') (d : (D, M) ⫫ (D', M')) (a : IsRat φ (D ⊓ M)) (b : IsRat φ (D' ⊓ M')) : IsRat φ (Z ⊓ (M ⊔ M')) := by
  have e := (apart_prod.1 d).imp (apart_prod.1 ·.symm) (apart_prod.1 ·.symm)
  convert h.inf (a.sup b) using 1
  refine Submodule.ext fun x => and_congr_right fun m => .symm ((mem_sup_inf (inf_apart e.1.1 e.2.1) (inf_apart e.1.2 e.2.2) (l m).1).trans ?_)
  rw [sup_comm, sup_comm M]; exact mem_sup_inf e.1.2.symm e.2.2.symm (l m).2

theorem Arm.isRat_stem (A : Arm γ K v) : IsRat γ.emb.toOpHom (A.m.deg _ (A.m.a · + (K.centre : ℤ)) ⊓ A.second.stem _ A.m.1) := by
  rw [← inf_assoc]
  have rat := A.m_rat.1.inf (.iInf fun k => (A.second_rat.copy (A.second.g k)).1)
  generalize e : A.m.deg γ.filter _ ⊓ _ = Z at rat ⊢
  have all : ∀ N ∈ A.m.1 :: List.ofFn A.second.nth, ∃ y, N.Rational y (marksAndDuals S) ∧ Z ≤ N.deg _ y :=
    List.forall_mem_cons.2 ⟨⟨_, A.m_rat, e.ge.trans inf_le_left⟩, List.forall_mem_ofFn_iff.2 fun k => ⟨_, A.second_rat.copy _, e.ge.trans (inf_le_right.trans (iInf_le _ k))⟩⟩
  have dis : (A.m.1 :: List.ofFn A.second.nth).Pairwise (Disjoint ·.sites ·.sites) :=
    .cons (List.forall_mem_ofFn_iff.2 fun k => .mono A.m_sites.le ((A.second.subset k).trans A.second_sites) zone_disjoint) (List.pairwise_ofFn.2 fun _ _ l => A.second.disjoint l.ne)
  clear e
  generalize List.ofFn A.second.nth = L, A.m.1 = N at all dis
  induction L generalizing N with
  | nil => exact rat.inf .top
  | cons N' L ih =>
    obtain ⟨y, ry, ly⟩ := all N (by simp)
    obtain ⟨z, rz, lz⟩ := all N' (by simp)
    have l (N : Model R S γ.n) y c := lies_prod.2 ⟨(N.lies_deg γ.filter).apply y, (N.lies_mark γ.filter).apply c⟩
    convert (IsRat.iInf fun p => rat.inf_sup (le_inf ly lz) ((l ..).apart (l ..) (List.rel_of_pairwise_cons dis (by simp))) (ry.2 _ (.inl ⟨p, rfl⟩)) (rz.2 _ (.inr ⟨p, rfl⟩))).inf
      (ih N' (fun _ m => all _ (.tail _ m)) dis.of_cons) using 1
    ext x; by_cases m : x ∈ Z <;> simp only [path, Submodule.mem_inf, Submodule.mem_iInf, m, true_and, false_and, and_false]

abbrev dual (j : Option S.Spot) : S.Mark := j.elim .zero (·.dual 1)
abbrev dual₂ : Option S.Spot ⊕ Option S.Spot → (S.prod S).Mark := Sum.elim (dual · |>.inl S) (dual · |>.inr S)

theorem Arm.exists_ends (A : Arm γ K v) {a : S.ι → ℝ} (l : ∀ k, (K.a + K.centre : ℕ) ≤ a k) : ∃ w, A.Ends w ∧ (w.a · + (K.centre : ℤ)) = a :=
  let ⟨_, w, s, e, L, _⟩ := (exists_window γ (piece 3 A.frame) (a · - K.centre) K.len).exists
  ⟨w, ⟨s.trans (zone_one 3).symm, by simpa [e, le_sub_iff_add_le] using l, L⟩, by simp [e]⟩

variable [Nonempty S.ι]

namespace Slot
variable (s : Slot A E)

abbrev marks (w : Window R S γ.n) (c : S.Mark) := along (E.copy s.g) (w.mark γ.filter c)
abbrev head := s.main ⊓ (s.var A.m).deg K.centre
abbrev near := s.home ∪ s.g '' zone A.frame {0, 1, 2}

variable (X) in
def data : Option S.Spot → Submodule 𝕍 𝕍
  | none => X ⊓ s.head ⊓ along (E.copy s.g) (A.second.stem _ A.m.1)
  | some p => along (E.copy s.g) ((A.second.nth (.last _)).deg _ (fun _ => (K.a + K.a : ℕ)) ⊓ (A.second.nth (.last _)).mark _ p.mark)

instance [Module.Finite 𝕍 X] (j) : Module.Finite 𝕍 (s.data X j) := by cases j <;> rw [data] <;> infer_instance

theorem lies_head : Lies s.near s.head :=
  have l {x} (m : x ∈ v.pairRing A.first.sites _ A.m) : Lies s.near (s.β x) := s.lies zone_subset (Lies.mono (A.first_lies m) (Set.union_subset_union_right _ zone_mono))
  have L := A.smooths.link
  lies_inf (lies_inf (lies_span (l (L.2.1 (.inr ⟨_, rfl⟩)))) (lies_iInf fun r => lies_pre lies_bot (l (L.right r)))) (lies_span (l (L.2.2 (.inr ⟨_, rfl⟩))))

theorem lies_stem : Lies (s.g '' zone A.frame {0, 1, 2}) (along (E.copy s.g) (A.second.stem _ A.m.1)) := by
  have sub k : (A.second.nth k).sites ⊆ zone A.frame {0, 1, 2} := ((A.second.subset k).trans A.second_sites).trans zone_mono
  refine E.lies_along _ (lies_inf (lies_iInf fun k => ((Model.lies_deg ..).apply _).mono (sub k)) ?_)
  have all : ∀ N ∈ A.m.1 :: List.ofFn A.second.nth, N.sites ⊆ zone A.frame {0, 1, 2} := List.forall_mem_cons.2 ⟨A.m_sites.subset.trans zone_mono, List.forall_mem_ofFn_iff.2 sub⟩
  generalize List.ofFn A.second.nth = L, A.m.1 = N at all
  induction L generalizing N with
  | nil => exact lies_top
  | cons N' L ih =>
    exact lies_inf (lies_iInf fun p => lies_sup (((N.lies_mark _).apply _).mono (all N (by simp))) (((N'.lies_mark _).apply _).mono (all N' (by simp))))
      (ih N' fun _ m => all _ (.tail _ m))

theorem lies_data (l : Lies T X) (sub : s.near ⊆ T) : Lies T (s.data X) := lies_pi.2 fun
  | none => lies_inf (lies_inf l (s.lies_head.mono sub)) (s.lies_stem.mono (Set.subset_union_right.trans sub))
  | some _ => (E.lies_along _ ((lies_inf ((Model.lies_deg ..).apply _) ((Model.lies_mark ..).apply _)).mono
    (((A.second.subset _).trans A.second_sites).trans (zone_mono (t := {0, 1, 2}))))).mono (Set.subset_union_right.trans sub)

theorem isRat_data (ext : ∀ Y, IsRat γ.emb.toOpHom Y → IsRat γ'.emb.toOpHom (along E.ι.toRingHom Y)) (h : IsRat γ'.emb.toOpHom (X ⊓ s.head)) : ∀ j, IsRat γ'.emb.toOpHom (s.data X j)
  | some p => by rw [data, E.along_copy]; exact (ext _ ((A.second_rat.copy _).2 _ (.inl ⟨p, rfl⟩))).smul _
  | none => by
    convert h.inf ((ext _ A.isRat_stem).smul s.g) using 1
    rw [← E.along_copy, ← A.m.deg_eq (A.m_L ▸ K.centre_mem), along_inf, along_span, ← inf_assoc (X ⊓ s.head), data]
    exact congrArg (· ⊓ _) (left_eq_inf.2 (inf_le_right.trans (inf_le_right.trans (s.var_eq A.m_sites ▸ le_rfl))))

theorem exists_window (e : A.Ends w) : ∃ w' : Window R S γ'.n, w'.sites = s.g '' zone A.frame {3} ∧ w'.a = w.a ∧ w'.L = K.len ∧ w'.C = w.C ∧ w'.var _ = s.var w ∧ w'.mark _ = s.marks w := by
  simpa only [e.sites, e.len, s.var_eq e.sites, ← funext_iff] using E.exists_window s.g w

theorem port (e : A.Ends w) {t} (m : t ∈ Finset.Icc (0 : ℤ) K.len) : Port γ' (s.g '' zone A.frame {3}) w.C (w.a · + t) ((s.var w).deg t) (s.marks w) :=
  let ⟨w', sites, a, L, C, x, marks⟩ := s.exists_window e; ⟨w'.1, a ▸ w'.has (L ▸ m), sites, C, a ▸ x ▸ (w'.deg_eq (L ▸ m)).symm, marks⟩

theorem along_deg {z} (e : w.sites = zone A.frame z) (t) : along (E.copy s.g) ((w.var γ.filter).deg t) = (s.var w).deg t := by rw [s.var_eq e]; exact along_span

theorem along_tail (e : A.Ends w) (t) : along (E.copy s.g) (A.tail w t) =
    (s.var A.m).deg K.centre ⊓ (s.var w).deg t ⊓ (along (E.copy s.g) (A.second.stem _ A.m.1) ⊓ along (E.copy s.g) ((A.second.nth (.last _)).diag _ w.1)) :=
  along_inf.trans (congrArg₂ _ (along_inf.trans (congrArg₂ _ (s.along_deg A.m_sites _) (s.along_deg e.sites t))) along_inf)

theorem success_eq (e : A.Ends w) {t} (m : t ∈ Finset.Icc (0 : ℤ) K.len) [Module.Finite 𝕍 X] (l : Lies (s.g '' zone A.frame {3})ᶜ (s.data X)) :
    (s.var w).deg t ⊓ ⨅ j, s.data X j ⊔ s.marks w (dual j) = X ⊓ s.success w t := by
  have p := s.port e m
  have d : Disjoint (s.g '' zone A.frame {3}) (s.g '' (A.second.nth (.last _)).sites) :=
    Set.disjoint_image_of_injective s.g.injective (.mono_right ((A.second.subset _).trans A.second_sites) zone_disjoint)
  have le : A.second.stem γ.filter A.m.1 ≤ (A.second.nth (.last _)).deg _ fun _ => (K.a + K.a : ℕ) := fun _ m => (Submodule.mem_iInf _).1 (Submodule.mem_inf.1 m).1 (.last _)
  trans (s.var w).deg t ⊓ (s.data X none ⊓ along (E.copy s.g) ((A.second.nth (.last _)).diag _ w.1))
  · rw [iInf_option, along_iInf (E.copy s.g) fun p : S.Spot => (A.second.nth (.last _)).mark γ.filter p.mark ⊔ w.mark _ (p.dual 1)]
    refine Submodule.ext fun x => and_congr_right fun k => (and_congr_left' (p.zero (l.apply none) k)).trans (and_congr_right fun k => ?_)
    simp only [SetLike.mem_coe, Submodule.mem_iInf, data, along_inf, along_sup]
    exact forall_congr' fun q => mem_sup_inf ((p.lies.2 _).apart (E.lies_along _ ((Model.lies_deg ..).apply _)) d) ((p.lies.2 _).apart (E.lies_along _ ((Model.lies_mark ..).apply _)) d)
      (along_mono le (Submodule.mem_inf.1 k).2)
  rw [success, s.along_tail e, data, head]
  exact (by intros; ac_rfl : ∀ W X M D Y Z : Submodule 𝕍 𝕍, W ⊓ (X ⊓ (M ⊓ D) ⊓ Y ⊓ Z) = X ⊓ (M ⊓ (D ⊓ W ⊓ (Y ⊓ Z)))) _ _ _ _ _ _

theorem lies_tail (e : A.Ends w) (t) : Lies (s.g '' zone A.frame {0, 1, 2, 3}) (along (E.copy s.g) (A.tail w t)) := by
  rw [Arm.tail, Middle.chain, along_inf, along_inf (X := A.second.stem _ _)]
  exact lies_inf (E.lies_along _ (lies_inf (lies_span ((A.m.lies_ops _ (.inr ⟨_, rfl⟩)).mono (A.m_sites.subset.trans zone_mono)))
    (lies_span ((w.lies_ops _ (.inr ⟨_, rfl⟩)).mono (e.sites.subset.trans zone_mono))))) (lies_inf (s.lies_stem.mono (Set.image_mono zone_mono))
      (E.lies_along _ (lies_iInf fun _ => lies_sup (((Model.lies_mark ..).apply _).mono (((A.second.subset _).trans A.second_sites).trans zone_mono))
        (((Model.lies_mark ..).apply _).mono (e.sites.subset.trans zone_mono)))))
end Slot

theorem Compatible.near_off {s : ν → Slot A E} (h : Compatible s) (k) : (s k).near ⊆ (zones s {3, 4})ᶜ :=
  Set.union_subset ((h.home_subset_compl_frames k).trans (Set.compl_subset_compl.2 zones_subset)) ((Set.subset_iUnion (fun k => (s k).g '' _) k).trans (Disjoint.subset_compl_right h.zones_disjoint))

theorem zone_le {s : ν → Slot A E} {z z'} (k) (l : z ⊆ z' := by decide) : (s k).g '' zone A.frame z ⊆ zones s z' :=
  (Set.image_mono (zone_mono l)).trans (Set.subset_iUnion (fun k => (s k).g '' _) k)

theorem Compatible.lies_data {s : ν → Slot A E} (h : Compatible s) (l : Lies (frames s)ᶜ X) (k) : Lies (zones s {3, 4})ᶜ ((s k).data X) :=
  (s k).lies_data (l.mono (Set.compl_subset_compl.2 zones_subset)) (h.near_off k)

theorem segre_onto (s t : Slot A E) (w w' a b) : ∃ j, (s.var w).x (segre S j).1 = (s.var w).x a ∧ (t.var w').x (segre S j).2 = (t.var w').x b :=
  ((exists_segre S).choose_spec.2 a b).imp fun j e => by simp only [Window.var, Var.lim, Var.map, Window.varAt, axis, Blocks.axes, segre, e, and_self]

variable [RamanujanBound.IsHard (lin R)] [AlgClosed R] (Z : RamanujanBound.Variety Qbar) [Embedded Z S]

set_option maxHeartbeats 600000 in
theorem Compatible.exists_class {s : Slot A E} (h : Compatible fun _ : Unit => s) (good : s.Good X) {o} (p : Projects o Y) (lo : Lies (s.g '' .range A.frame)ᶜ o)
    (keeps : o ∈ keeping (X ⊓ s.head)) (rat : ∀ j, IsRat γ'.emb.toOpHom (s.data (X ⊓ Y) j)) : ∃ x, HasClass γ' Z (K.a + K.centre) dual (s.data (X ⊓ Y)) x := by
  have := good.finite; have := p.finite
  have l := (h.lies_data (lies_compl_iUnion fun _ => lies_inf good.lies (p.span ▸ lies_span lo)) ()).mono (Set.compl_subset_compl.2 (zone_le (z := {3}) ()))
  refine hasClass_of rat (((Set.countable_range _).mono zone_subset).image _) l fun f lf eq a low => ?_
  obtain ⟨w, e, rfl⟩ := A.exists_ends low
  obtain ⟨w', sites, a, L, -, var, marks⟩ := s.exists_window e
  obtain ⟨M, -, r, same⟩ := h.regular (by simp) (fun _ => e) fun _ => good
  rw [← a, w'.defect_iff (liesOn_problem (sites ▸ lf)) (by simp) (by grind only [Smoother.len, Smoother.high]), var]
  replace r := Acyclic.congr (D' := fun k => X ⊓ s.success w (K.centre + k)) (r () (fun _ => K.centre) (fun _ => by grind only [Smoother.centre])
    fun _ => by simp; grind only [Smoother.centre, Smoother.high]) fun k l => by
      rw [same _ fun _ => by simp at l ⊢; grind only [Smoother.centre, Smoother.high], iInf_unique]; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  refine (r.retract (D' := fun k => X ⊓ Y ⊓ s.success w (K.centre + k)) (act o) (fun j => commute_act (commute_lies lo
    ((s.lies_zone (e.sites ▸ w.lies_ops _ (.inl ⟨j, rfl⟩))).mono (Set.image_mono zone_subset)) disjoint_compl_left)) (fun k x m => ?_) fun _ _ m => ⟨⟨m.1.1, m.2⟩, p.mul m.1.2⟩).congr fun k le => ?_
  · have := keeps x ⟨m.1, m.2.1, by rw [s.var_eq A.m_sites]; exact along_span.le (along_mono (inf_le_left.trans inf_le_left) m.2.2)⟩
    exact ⟨⟨this.1, Y.smul_mem x p.mem⟩, this.2.1, keeps_apart (((s.lies_tail e _).mono (Set.image_mono zone_subset)).apart lo disjoint_compl_right) x m.2.2⟩
  have m : (K.centre + k : ℤ) ∈ Finset.Icc (0 : ℤ) K.len := by simp at le ⊢; grind only [Smoother.len, Smoother.high]
  rw [← s.success_eq e m l, ← eq, ← (s.port e m).meet_eq lf, inf_comm, ← marks]; rfl

set_option maxHeartbeats 600000 in
theorem Compatible.exists_class₂ {s : Fin 2 → Slot A E} (h : Compatible s) (good : ∀ k, (s k).Good X) (rat : ∀ k j, IsRat γ'.emb.toOpHom ((s k).data X j)) :
    ∃ x, HasClass γ' (Z.prod Z) (K.a + K.centre) dual₂ (Sum.elim ((s 0).data X) ((s 1).data X)) x := by
  have := (good 0).finite
  have o := h.lies_data (h.spins good).1.lies
  have l := (lies_elim (o 0) (o 1)).mono (Set.compl_subset_compl.2 (Set.union_subset (zone_le (z := {3}) 0) (zone_le (z := {3}) 1)))
  have c := (Set.countable_range A.frame).mono (zone_subset (s := {3}))
  refine hasClass_of (Sum.rec (rat 0) (rat 1)) ((c.image _).union (c.image _)) l fun f lf eq a low => ?_
  obtain ⟨w, e, rfl⟩ : ∃ w : Fin 2 → Window R S γ.n, (∀ k, A.Ends (w k)) ∧ Sum.elim ((w 0).a · + (K.centre : ℤ)) ((w 1).a · + (K.centre : ℤ)) = a :=
    let ⟨w, e, p⟩ := A.exists_ends (low <| .inl ·); let ⟨w', e', p'⟩ := A.exists_ends (low <| .inr ·); ⟨![w, w'], by simp [e, e'], funext (Sum.rec (congrFun p) (congrFun p'))⟩
  choose w' sites a L _ var marks using fun k => (s k).exists_window (e k)
  obtain ⟨M, ⟨_, mod⟩, r, same⟩ := h.regular (by simp) e good
  have := mod.finite
  have d := (h.disjoint zero_ne_one).mono (Set.image_mono (zone_subset (s := {3}))) (Set.image_mono (zone_subset (s := {3})))
  rw [← a, ← a, (w' 0).defect_pair (w' 1) (by rwa [sites, sites]) (liesOn_problem (by rwa [sites, sites])) (by simp) (by grind only [Smoother.len, Smoother.high]), var, var]
  refine ((mod.vars.segre (p := 0) (q := 1) (fun k j => (mod.ops k _ (.inl ⟨j, rfl⟩)).2) (segre_onto _ _ _ _) fun _ => K.centre).1 fun a _ b _ i _ => r _ _ ?_ ?_).congr fun k le => ?_
  · simp [Pi.le_def]; grind only [Smoother.centre]
  · fin_cases i <;> simp [Pi.le_def] <;> grind only [Smoother.centre, Smoother.high]
  rw [Fintype.card_fin] at le
  have m : (K.centre + k : ℤ) ∈ Finset.Icc (0 : ℤ) K.len := by simp; grind only [Smoother.len, Smoother.high]
  have p k := (s k).port (e k) m
  rw [show ((fun _ => (K.centre : ℤ)) + (k : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 2 → ℤ) = fun _ => (K.centre + k : ℤ) by simp [funext_iff],
    same _ fun _ => by simp [Smoother.high, room]; grind only [Smoother.centre], iInf_two, inf_inf_distrib_left,
    ← (s 0).success_eq (e 0) m ((o 0).mono (Set.compl_subset_compl.2 (zone_le 0))), ← (s 1).success_eq (e 1) m ((o 1).mono (Set.compl_subset_compl.2 (zone_le 1)))]
  refine ((p 0).beside (p 1) d l).symm.trans ?_
  rw [← eq, ← ((p 0).prod (p 1) d).meet_eq lf, inf_comm, ← marks, ← marks]
  simp only [Model.sol, Model.mark_prod]
end GaussianVarieties.Descent
