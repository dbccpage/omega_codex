import Gln.GaussianModel.Ramanujan.Gaussian.Frames
import Gln.GaussianModel.Ramanujan.Field.DeFinetti.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Label

noncomputable section

namespace RamanujanBound.Gauss
open GaussianFoundations GaussianFoundations.Galois MeasureTheory Filter Topology Function
open GaussianFoundations.Laurent (Op Products)

section
variable {L : Lin} [Tensor L] [Complete L] [Products L] {T U : Type} [MeasurableSpace T] [MeasurableSpace U] (u : Label L T) {V : Set U}

def proj : Laurent.Label (Op L) T := Laurent.Label.equivEvents.symm u

@[simp] theorem events_proj : (proj u).events = u := Laurent.Label.equivEvents.apply_symm_apply u

theorem range_proj (V) : (proj u V).range = u V := congrArg (·.event V) (events_proj u)

theorem norm_proj {V} (m : MeasurableSet V) : ‖proj u V‖ = u.law.real V := (congrArg rk (range_proj u V)).trans (u.rk_eq m)

theorem proj_map {f : T → U} {k} (m : MeasurableSet V) : proj (u.map f k) V = proj u (f ⁻¹' V) := by
  rw [show proj (u.map f k) = (proj u).map f k from Laurent.Label.events_inj.1 (by simp)]; simp [m]

omit [Tensor L] [Complete L] [Products L] in
theorem range_le_iff {e f : Op L} (i : f * f = f) : e.range ≤ f.range ↔ f * e = e :=
  ⟨fun h => Op.ext fun a => (Op.mem_range_idem i).1 (h (x := fun _ => e a) (by simp)), fun h => h ▸ Op.range_mul_le⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (C : Cubes L (∀ i, Ω i))

def IsEvent (I : Finset ι) (x : Op L) : Prop := ∃ (f : Frame Ω) (V : _), f.I = I ∧ MeasurableSet V ∧ proj (f.obs C) V = x

variable {C}

theorem IsEvent.mul {I J x y} (h : IsEvent C I x) (k : IsEvent C J y) (d : Disjoint I J) :
    Commute x y ∧ IsEvent C (I ∪ J) (x * y) ∧ ‖x * y‖ = ‖x‖ * ‖y‖ := by
  obtain ⟨f, V, rfl, v, rfl⟩ := h; obtain ⟨g, W, rfl, w, rfl⟩ := k
  have a : MeasurableSet ((fun (x : f.E ⊕ g.E → ℝ) k => x (.inl k)) ⁻¹' V) := v.preimage (by fun_prop)
  have b : MeasurableSet ((fun (x : f.E ⊕ g.E → ℝ) k => x (.inr k)) ⁻¹' W) := w.preimage (by fun_prop)
  rw [norm_proj _ v, norm_proj _ w, ← f.law_union C g d, ← (f.map_obs_union C g d).1, ← (f.map_obs_union C g d).2, proj_map _ v, proj_map _ w,
    (proj _).mul a b]
  exact ⟨Laurent.Label.commute_apply .., ⟨f.union g d, _, rfl, a.inter b, rfl⟩, norm_proj _ (a.inter b)⟩

theorem isEvent_prod {G : Type} {I : G → Finset ι} {x : G → Op L} (h : ∀ g, IsEvent C (I g) (x g)) {s : List G} (d : s.Pairwise (Disjoint on I)) :
    ‖(s.map x).prod‖ = (s.map (‖x ·‖)).prod ∧ ∃ J, IsEvent C J (s.map x).prod ∧ ∀ K, (∀ g ∈ s, Disjoint K (I g)) → Disjoint K J := by
  induction d with
  | nil => exact ⟨by simp, ∅, ⟨⟨∅, Unit, _, .single _⟩, .univ, rfl, .univ, by simp⟩, by simp⟩
  | cons d _ ih =>
    obtain ⟨n, J, e, k⟩ := ih
    obtain ⟨-, a, b⟩ := (h _).mul e (k _ d)
    exact ⟨by simp only [List.map_cons, List.prod_cons, b, n], _, a, fun K m => Finset.disjoint_union_right.2 ((List.forall_mem_cons.1 m).imp_right (k K))⟩

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)] {K : Type} (f : K → Frame Ω)

structure Event where
  k : K
  V : Set ((f k).E → ℝ)
  measurable : MeasurableSet V
  site : (f k).I → Site

instance : MulAction Laurent.Sym (Event f) where
  smul g x := ⟨x.k, x.V, x.measurable, g ∘ x.site⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem exists_local [∀ i, Nonempty (Ω i)] {p : ℕ} (F : Fld p) [Products F.L] (C : ∀ (X : Type) [Fintype X] [Nonempty X], Cubes F.L X) (c : ι → Site) :
    ∃ F' ≥ F, ∃ u : ∀ k, Label F'.L ((f k).E → ℝ), (∀ k, (u k).law = normal ((f k).e · |>.H) ∧ (u k).In (On (c '' (f k).I))) ∧
      ∀ {k l} {A : Finset (f k).E} {B : Finset (f l).E} {P}, Builds ((f k).e '' A) P → Builds ((f l).e '' B) P →
        ∀ t, u k {x | t ≤ ∑ i ∈ A, x i} ≤ u l {x | t ≤ ∑ i ∈ B, x i} := by
  let ρ (N : Finset Site) (s : Site) : Option N := if h : s ∈ N then some ⟨s, h⟩ else none
  let reg N k (s : (f k).I → Site) i := if h : i ∈ (f k).I then ρ N (s ⟨i, h⟩) else none
  let w N k s : Label F.L ((f k).E → ℝ) := ((f k).place (reg N k s)).obs (C _)
  let e N (x : Event f) : Op F.L := proj (w N x.k x.site) x.V
  let supp (x : Event f) := Finset.univ.image x.site
  have event N x : IsEvent (C _) ((f x.k).place (reg N x.k x.site)).I (e N x) := ⟨_, _, rfl, x.measurable, rfl⟩
  have apart x y (d : Disjoint (supp x) (supp y)) : ∀ᶠ N in atTop, Disjoint ((f x.k).place (reg N x.k x.site)).I ((f y.k).place (reg N y.k y.site)).I := by
    filter_upwards [eventually_ge_atTop (supp x), eventually_ge_atTop (supp y)] with N a b
    refine Finset.disjoint_iff_ne.2 (Finset.forall_mem_image.2 fun i m => Finset.forall_mem_image.2 fun j n h => ?_)
    have u : x.site ⟨i, m⟩ ∈ supp x := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have v : y.site ⟨j, n⟩ ∈ supp y := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.disjoint_iff_ne.1 d _ u _ v (by simpa [reg, ρ, m, n, a u, b v] using congrArg Prod.fst h)
  obtain ⟨F', _, A, le, smul, norm, rel⟩ := F.exists_of_projections (l := atTop) supp (fun g x => (Finset.image_image (f := x.site) (g := g)).symm)
    (fun g x h => congrArg (Event.mk x.k x.V x.measurable) (funext fun i => h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    e (fun x => (normal ((f x.k).e · |>.H)).real x.V) (fun _ _ => rfl) (fun _ => .of_forall fun _ => Laurent.Label.idem ..)
    (fun x y d => (apart x y d).mono fun N d => ((event N x).mul (event N y) d).1) fun s d => tendsto_nhds_of_eventually_eq <| by
      filter_upwards [s.finite_toSet.eventually_all.2 fun x _ => s.finite_toSet.eventually_all.2 fun y _ => eventually_imp_distrib_left.2 (apart x y)] with N h
      rw [(isEvent_prod (event N) (d.imp_of_mem fun a b => h _ a _ b)).1]
      exact congrArg _ (List.map_congr_left fun x _ => (norm_proj _ x.measurable).trans (congrArg (Measure.real · x.V) (Frame.law_place ..)))
  have rel (a b : FreeRing (Event f)) (h : ∀ (g : Laurent.Sym) N, FreeRing.lift (e N <| g • ·) a = FreeRing.lift (e N <| g • ·) b) :
      FreeRing.lift A a = FreeRing.lift A b := by
    simpa only [map_sub, sub_eq_zero] using rel (a - b) fun g => .of_forall fun N => by rw [map_sub, h, sub_self]
  have mul x y z (h : ∀ (g : Laurent.Sym) N, e N (g • x) * e N (g • y) = e N (g • z)) : A x * A y = A z := by
    simpa only [map_mul, FreeRing.lift_of] using rel (.of x * .of y) (.of z) (by simpa only [map_mul, FreeRing.lift_of])
  have compl x y (h : ∀ (g : Laurent.Sym) N, e N (g • x) = 1 - e N (g • y)) : A x = 1 - A y := by
    simpa only [map_sub, map_one, FreeRing.lift_of] using rel (.of x) (1 - .of y) (by simpa only [map_sub, map_one, FreeRing.lift_of])
  have label k : ∃ u : Label F'.L ((f k).E → ℝ), u.law = normal ((f k).e · |>.H) ∧ ∀ V m, u V = (A ⟨k, V, m, (c ·)⟩).range := by
    classical
    refine ⟨Laurent.Label.events ⟨fun V => if m : MeasurableSet V then A ⟨k, V, m, (c ·)⟩ else 0, normal ((f k).e · |>.H), fun a b => ?_, fun a => ?_,
      fun a => by simp only [a, dite_true, norm], fun a => by simp only [a, dite_false]⟩, rfl, fun V m => by simp only [Laurent.Label.events_apply, m, dite_true]⟩
    · simp only [a, b, a.inter b, dite_true]; exact mul _ _ _ fun g N => (proj (w N k _)).mul a b
    · simp only [a, a.compl, dite_true]; exact compl _ _ fun g N => (proj (w N k _)).compl a
  choose u law range using label
  refine ⟨F', le, u, fun k => ⟨law k, (u k).in_of_measurable fun V m => ⟨_, le_rfl, (Set.toFinite _).countable, fun g h => ?_⟩⟩, fun {k l S T P} a b t => ?_⟩
  · rw [range k V m, ← Op.range_smul, ← smul]
    exact congrArg (fun s => (A ⟨k, V, m, s⟩).range) (funext fun i => h _ ⟨i, i.2, rfl⟩)
  have m {E : Type} (S : Finset E) : MeasurableSet {x : E → ℝ | t ≤ ∑ i ∈ S, x i} := measurableSet_le measurable_const (by fun_prop)
  have step {k} {S : Finset (f k).E} (a : Builds ((f k).e '' S) P) (g : Laurent.Sym) N : (e N (g • ⟨k, _, m S, (c ·)⟩)).range =
      (C (∀ j : Option N × ι, Ω j.2)).pos {(⊥, P.comap fun x i => x (ρ N (g (c i)), i))} t := by
    refine (range_proj ..).trans (((((f k).place (reg N k fun i => g (c i))).hasWeight (C _) (A := S) (P := P.comap fun x i => x (reg N k (fun i => g (c i)) i, i))
      (by rw [Set.image_comp]; exact a.comap _)).step t).symm.trans ?_)
    have (x : ∀ j : Option N × ι, Ω j.2) : P.val (fun i => x (reg N k (fun i => g (c i)) i, i)) = P.val fun i => x (ρ N (g (c i)), i) :=
      Var.le_def.1 ((f k).le_coords a) _ _ (Var.val_finsetSup.2 fun i h => Var.val_of.2 (congrArg (β := Ω i) (fun r => x (r, i))
        (show reg N k (fun i => g (c i)) i = ρ N (g (c i)) from dite_eq_left h)))
    congr 4; ext; simp only [Var.val_comap, this]
  rw [range k _ (m S), range l _ (m T), ← mul ⟨l, _, m T, (c ·)⟩ ⟨k, _, m S, (c ·)⟩ ⟨k, _, m S, (c ·)⟩ fun g N =>
    (range_le_iff (Laurent.Label.idem ..)).1 ((step a g N).trans (step b g N).symm).le]
  exact Op.range_mul_le

end RamanujanBound.Gauss
