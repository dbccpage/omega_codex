import Gln.GaussianModel.Foundations.Slopes.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic

noncomputable section
namespace LanglandsGroupTheory.SubspaceFromEquations.Degree
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset

variable {L : Lin} {ι H I : Type} [Finite ι] [Fintype H] {f g : ι → Laurent.Op L} {c : ι → H} {p : ι → Prop} {X Y : L.Sub ι} {B : H → L.Sub ι}

theorem mem_graph {e : Laurent.Op L} {x} : x ∈ e.graph ↔ e (x (.inl ())) = x (.inr ()) := by
  rw [← Sum.elim_comp_inl_inr x]; exact Op.rel_graph

def diag (f : ι → Laurent.Op L) : L.Map ι ι :=
  ⟨fun x a => f a (x a), inter fun a => (f a).graph.comap (.pull (Sum.map (fun _ => a) fun _ => a)), by simp [Lin.Sub.Rel, mem_graph, funext_iff]⟩

@[simp] theorem diag_apply (x) : diag f x = fun a => f a (x a) := rfl

theorem diag_mem (P : Class L) (h : ∀ a, P (f a).graph) : P (diag f).graph := by
  convert P.inter fun a => P.comap (f := .pull (Sum.map (fun _ => a) fun _ => a)) (h a)
  ext; simp [Lin.Map.mem_graph, mem_graph, funext_iff]

theorem image_mem (P : Class L) (h : ∀ a, P (f a).graph) (x : P X) : P ((diag f).image X) := P.relImage (diag_mem P h) x

open Classical in
def mask (p : ι → Prop) : Mat ι ι := .of fun x a => if p a then x a else 0

@[simp] theorem mask_app {M : Type} [AddCommGroup M] [DecidablePred p] (x : ι → M) : (mask p).app x = fun a => if p a then x a else 0 := by
  simp only [mask, Mat.of_app]; congr!

def glue (c : ι → H) (B : H → L.Sub ι) : L.Sub ι := inter fun h => (B h).comap (mask (c · = h))

def inner (c : ι → H) (X : L.Sub ι) (h : H) : L.Sub ι := X ⊓ ker (mask (c · ≠ h))
def outer (c : ι → H) (X : L.Sub ι) (h : H) : L.Sub ι := X.map (mask (c · = h))

theorem inner_le_outer (h) : inner c X h ≤ outer c X h := by
  classical
  refine fun x m => ⟨x, m.1, ?_⟩
  have := m.2; simp_all [funext_iff, eq_comm]

theorem outer_apply (h x) (m : x ∈ outer c X h) (a) (n : c a ≠ h) : x a = 0 := by
  classical
  obtain ⟨x, -, rfl⟩ := m; simp [n]

theorem inner_image (u : ∀ a, IsUnit (f a)) (h) : inner c ((diag f).image X) h = (diag f).image (inner c X h) := by
  classical
  rw [inner, ← Lin.Map.image_inf_preimage, inner]; congr 2; ext
  simp [funext_iff, map_eq_zero_iff _ (Op.isUnit_iff_bijective.1 (u _)).1]

theorem outer_image (h) : outer c ((diag f).image X) h = (diag f).image (outer c X h) := by
  classical
  ext; simp [outer, apply_ite (f _)]

theorem injective_diag (u : ∀ a, IsUnit (f a)) : Function.Injective (diag f) := fun _ _ e =>
  funext fun a => (Op.isUnit_iff_bijective.1 (u a)).1 (congrFun e a)

variable [World L]

def defect (c : ι → H) (X : L.Sub ι) : ℝ := ∑ h, (rk (outer c X h) - rk (inner c X h))

theorem deg_glue (s : ∀ h, ∀ x ∈ B h, ∀ a, c a ≠ h → x a = 0) (b : ∀ h, Bdl (B h)) (D : H → ι → L.Div) :
    deg (fun a => D (c a) a) (glue c B) = ∑ h, deg (D h) (B h) := by
  classical
  rw [← deg_pi (fun k : H × ι => D k.1 k.2) b, ← deg_map_eq (f := .of fun x (k : H × ι) => if c k.2 = k.1 then x k.2 else 0)
    (g := .pull fun a => (c a, a)) (E := fun k => D k.1 k.2) (X := glue c B) ?_ (fun a x h => by simpa using h _ le_rfl)
    (by unfold glue; in_class) (by simp)]
  · congr; refine le_antisymm (map_le_iff.2 fun x m => by simpa [glue] using m) fun x m => ?_
    have e (h a) : (if c a = h then x (c a, a) else 0) = x (h, a) := by
      split_ifs with n
      · rw [n]
      · exact (s h _ (Lin.Sub.mem_pi.1 m h) a n).symm
    exact Lin.Sub.mem_map.2 ⟨fun a => x (c a, a), by simpa [glue, e] using m, by simp [e]⟩
  · rintro ⟨h, a⟩ x k
    simp only [Mat.of_app, ite_eq_right_iff]; rintro rfl; exact k _ le_rfl

def both (F : L.Map ι ι) (D E : ι → L.Div) (X : L.Sub ι) : ℝ := deg (Sum.elim D E) (F.graph ⊓ X.comap .fst)

theorem both_le {F : L.Map ι ι} (b : Bdl F.graph) (i : Function.Injective F) (x : Bdl X) (y : Bdl Y) (l : X ≤ Y) (D E : ι → L.Div) :
    both F D E Y + deg D X ≤ both F D E X + deg D Y ∧ both F D E Y + deg E (F.image X) ≤ both F D E X + deg E (F.image Y) := by
  have g : Bdl (F.graph ⊓ Y.comap .fst) := by in_class
  constructor
  · refine (deg_fibre (f := .fst) (D := Sum.elim D E) (E := D) (fun a x h => by simpa using h (.inl a) le_rfl) g x).trans_eq ?_
    rw [inf_assoc, ← comap_inf, inf_eq_right.2 l, map_inf_comap, Lin.Map.graph_total, top_inf_eq, sup_eq_left.2 l]; rfl
  · refine (deg_fibre (f := .snd) (D := Sum.elim D E) (E := E) (Z := F.image X) (fun a x h => by simpa using h (.inr a) le_rfl) g
      (Bdl.relImage b x)).trans_eq ?_
    congr 2
    · ext v; simp only [Lin.Sub.mem_inf, Lin.Map.mem_graph, mem_comap, Mat.pull_app, and_assoc]
      refine and_congr_right fun e => ?_
      simpa [← e, i.eq_iff] using @l _
    · rw [inf_comm]; exact sup_eq_left.2 (F.image_mono l)

theorem both_const {e : Laurent.Op L} (b : Bdl e.graph) (x : Bdl X) (i : Indep X e.graph) (D : ι → L.Div) (V V' : L.Div) :
    both (diag fun _ => e) (D · + V) (D · + V') X = rk X * deg (Sum.elim (fun _ => V) fun _ => V') e.graph + deg D X := by
  let ε : (Unit ⊕ Unit) × ι ≃ ι ⊕ ι := (Equiv.sumProdDistrib ..).trans (.sumCongr (.punitProd _) (.punitProd _))
  have : (diag fun _ => e).graph ⊓ X.comap .fst = (e.graph.tens X).reindex ε := by
    ext v
    simp only [Lin.Sub.mem_inf, Lin.Map.mem_graph, mem_reindex, mem_tens, mem_graph, diag_apply, funext_iff, Sum.forall, mem_comap, Mat.pull_app]
    exact and_congr_right fun h => ⟨fun m => ⟨fun _ => m, fun _ => by simpa [ε, h] using Op.apply_mem i m⟩, (·.1 ())⟩
  obtain ⟨S, o, o'⟩ := i.symm
  have t := World.deg_tens (Sum.elim (fun _ => V) fun _ => V') D o o' b x
  rw [Op.rk_graph, one_mul] at t
  rw [both, this, deg_reindex _ _ (Bdl.tens b x), ← t]; congr; funext k
  rcases k with ⟨_ | _, a⟩ <;> exact add_comm ..

variable {δ σ : ℝ} {J₀ : L.Div}

theorem one_slot {e : H → Laurent.Op L} {J : H → L.Div} (u : ∀ h, IsUnit (e h)) (b : ∀ h, Bdl (e h).graph) (d₀ : ddeg J₀ = 1)
    (d : ∀ h, ddeg (J h) = 1) (eq : ∀ h, -(1 + δ) ≤ deg (Sum.elim (fun _ => -J₀) fun _ => -J h) (e h).graph) (x : Bdl X)
    (i : ∀ h, Indep (inner c X h) (e h).graph) (i' : ∀ h, Indep (outer c X h) (e h).graph) (D : ι → L.Div) :
    deg D X - rk X - defect c X * δ ≤ deg (fun a => D a + -J (c a)) ((diag fun a => e (c a)).image X) := by
  classical
  set F := diag fun a => e (c a)
  have inj : Function.Injective F := injective_diag fun _ => u _
  have g : Bdl F.graph := diag_mem _ fun _ => b _
  have key {B : H → L.Sub ι} (s : ∀ h, ∀ x ∈ B h, ∀ a, c a ≠ h → x a = 0) (bd : ∀ h, Bdl (B h)) (i : ∀ h, Indep (B h) (e h).graph) :
      both F (D · + -J₀) (fun a => D a + -J (c a)) (glue c B) =
        ∑ h, (rk (B h) * deg (Sum.elim (fun _ => -J₀) fun _ => -J h) (e h).graph + deg D (B h)) := by
    simp only [← both_const (b _) (bd _) (i _), both]
    rw [← deg_glue (c := Sum.elim c c) ?_ fun h => Bdl.inf (diag_mem _ fun _ => b h) (Bdl.comap (bd h))]
    · congr
      · funext k; cases k <;> rfl
      · ext v
        simp only [F, glue, Lin.Sub.mem_inf, Lin.Sub.mem_inter, mem_comap, Lin.Map.mem_graph, diag_apply, mask_app, funext_iff, forall_and]
        refine and_congr ⟨fun k h a => ?_, fun k a => by simpa using k (c a) a⟩ (by simp only [Mat.pull_app]; rfl)
        by_cases n : c a = h <;> simp [n, ← k]
    · intro h v m
      have z := s h _ (mem_comap.1 m.2)
      rintro (a | a) n
      · simpa using z a n
      · simpa [show v (.inl a) = 0 by simpa using z a n] using (congrFun (Lin.Map.mem_graph.1 m.1) a).symm
  have s h x (m : x ∈ inner c X h) := outer_apply h x (inner_le_outer h m)
  have bi (h) : Bdl (inner c X h) := by unfold inner; in_class
  have bo (h) : Bdl (outer c X h) := Bdl.map x
  have l : glue c (inner c X) ≤ X := fun v m => by simpa using fun_sum_mem (s := univ) fun h _ => (mem_comap.1 (Lin.Sub.mem_inter.1 m h)).1
  have l' : X ≤ glue c (outer c X) := fun v m => Lin.Sub.mem_inter.2 fun _ => ⟨v, m, rfl⟩
  have fixed : F.image (glue c (inner c X)) = glue c (inner c X) := by
    refine eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun v m => Lin.Map.mem_preimage.2 (Lin.Sub.mem_inter.2 fun h => mem_comap.2 ?_))
      (F.rk_image_eq _ inj).ge
    convert Op.apply_mem (i h) (mem_comap.1 (Lin.Sub.mem_inter.1 m h)) using 1
    simp +contextual [F, apply_ite (e _)]
  have low := (both_le g inj (by unfold glue; in_class) x l (D · + -J₀) fun a => D a + -J (c a)).2
  have high := (both_le g inj x (by unfold glue; in_class) l' (D · + -J₀) fun a => D a + -J (c a)).1
  rw [fixed, key s bi i, deg_glue s bi fun h a => D a + -J h] at low
  rw [key outer_apply bo i', deg_glue outer_apply bo fun _ a => D a + -J₀] at high
  have := sum_le_sum fun h (_ : h ∈ univ) => mul_le_mul_of_nonneg_left (eq h) (sub_nonneg.2 (rk_mono (inner_le_outer (c := c) (X := X) h)))
  simp only [deg_add_const, map_neg, d, d₀, defect, sub_mul, sum_add_distrib, sum_sub_distrib, ← sum_mul] at low high this ⊢
  linarith

theorem all_slots {c : ι → I → H} {e : I → H → Laurent.Op L} {J : I → H → L.Div} {S : H → Set Site} (inj : ∀ a, (c a).Injective)
    (u : ∀ i h, IsUnit (e i h)) (b : ∀ i h, Bdl (e i h).graph) (o : ∀ i h, On (S h) (e i h).graph)
    (apart : Pairwise fun h h' => Disjoint (S h) (S h')) (d₀ : ddeg J₀ = 1) (d : ∀ i h, ddeg (J i h) = 1) (δ0 : 0 ≤ δ)
    (eq : ∀ i h, -(1 + δ) ≤ deg (Sum.elim (fun _ => -J₀) fun _ => -J i h) (e i h).graph) (x : Bdl X) (off : ∀ h, On (S h)ᶜ X)
    (small : ∀ i, defect (c · i) X ≤ σ) {l : List I} (n : l.Nodup) :
    -ht X - l.length * (rk X + σ * δ) ≤
      deg (fun a => -(l.map fun i => J i (c a i)).sum) ((diag fun a => (l.map fun i => e i (c a i)).prod).image X) := by
  classical
  induction l with
  | nil => simp [show (diag fun _ : ι => (1 : Laurent.Op L)) = 1 from rfl]
  | cons i l ih =>
    obtain ⟨new, n⟩ := List.nodup_cons.1 n
    replace ih := ih n
    set f := fun a => (l.map fun i => e i (c a i)).prod
    have uf (a) : IsUnit (f a) := List.prod_isUnit (by simp [u])
    have mem (P : Class L) (a) (h : ∀ i ∈ l, P (e i (c a i)).graph) : P (f a).graph :=
      List.prod_induction (fun e : Laurent.Op L => P e.graph) (fun _ _ h k => Op.graph_mul ▸ P.relComp h k) (Op.graph_one ▸ P.relOfMat) (by simpa)
    have indep {h Y} (le : Y ≤ outer (c · i) X h) (y : On (S h)ᶜ Y) : Indep ((diag f).image Y) (e i h).graph := by
      have : (diag f).image Y = (diag fun a => if c a i = h then f a else 1).image Y := by
        ext; simp only [Lin.Map.mem_image]
        refine exists_congr fun v => and_congr_right fun m => Eq.congr_left (funext fun a => ?_)
        by_cases k : c a i = h <;> simp [k, outer_apply h v (le m) a]
      refine Indep.symm ⟨S h, o i h, this ▸ image_mem _ (fun a => ?_) y⟩
      split_ifs with k
      · exact mem _ a fun j m => On.compl (o ..) (apart fun e => new (by rwa [inj a (k.trans (by rw [e]))]))
      · exact Op.graph_one ▸ Class.relOfMat _
    have step := one_slot (c := (c · i)) (u i) (b i) d₀ (d i) (eq i) (image_mem _ (fun a => mem _ a fun _ _ => b ..) x)
      (fun h => by rw [inner_image uf]; exact indep (inner_le_outer h) (by unfold inner; in_class))
      (fun h => by rw [outer_image]; exact indep le_rfl (Class.map _ (off h))) fun a => -(l.map fun i => J i (c a i)).sum
    simp only [defect, inner_image uf, outer_image, Lin.Map.rk_image_eq _ _ (injective_diag uf), ← Lin.Map.image_comp] at step
    simp only [List.map_cons, List.sum_cons, neg_add_rev, List.prod_cons, List.length_cons]
    refine le_trans ?_ step
    have := mul_le_mul_of_nonneg_right (small i) δ0
    unfold defect at this; push_cast; linarith

end LanglandsGroupTheory.SubspaceFromEquations.Degree
