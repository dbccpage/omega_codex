import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.LeafAxioms
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.SkodaComplex
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.DiagonalSums

noncomputable section
namespace SteinbergForms.Cycle.Split.Leaves
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame
open Minors.Modules (Plain Cuts factors)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I J V E : Type} [MulAction G P] [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
  [Fintype V] [Fintype E] {S : Variety Ω G P} {F : S.Ground} {U : Set Site} {ε : ℝ} {L : Leaves Ω G P I (Fin 2)} {W : Forest G V E} {T : V → Frame Ω G P}
  {mark : Fin 2 → V} {order : I → ℕ} {τ : Width} {α : Cell G} {n : ℕ} {p : Pick Ω G I (Fin 2)}
set_option linter.unusedSectionVars false

local notation "𝔹" => Finset.sup univ fun c => Forest.diag W T c (Forest.cell W c)

theorem Hang.plain (h : Hang F U L W T mark) (v : p.Valid L F.const U) (s a b ψ) :
    joint T ⊓ L.corner p.one s ⊓ ((T a).D (T b) ψ ⊔ (𝔹 ⊔ s.sup (L.thinLeafRelation (T ∘ mark) p.cell))) ≤
      joint T ⊓ L.corner p.one s ⊓ (T a).D (T b) ψ ⊔ (𝔹 ⊔ s.sup (L.thinLeafRelation (T ∘ mark) p.cell)) := by
  let A : Tuple Ω G P (V ⊕ I × Fin 2) := ⟨Sum.elim T L.frame.uncurry, by
    rintro (a | a) (b | b) n
    exacts [h.wide.sites (by simpa using n), (h.off ..).mono_left (h.frame a).2, ((h.off ..).mono_left (h.frame b).2).symm, h.apart (ne_of_apply_ne _ n)]⟩
  have d (a b ψ) : Plain (factors A) ((A.frame a).D (A.frame b) ψ) := .D (.inl ⟨a, rfl⟩) (.inl ⟨b, rfl⟩) ψ
  have cuts : Cuts (factors A) (joint T ⊓ s.inf L.space) := .inf (.finsetInf fun v _ => .frame (factors A) (.inl v))
    (.finsetInf fun i _ => .finsetInf fun c _ => .frame (factors A) (.inr (i, c)))
  have e : _ ⊓ ((T a).D (T b) ψ ⊔ (𝔹 ⊔ s.sup (L.thinLeafRelation (T ∘ mark) p.cell))) = _ := (cuts (d (.inl a) (.inl b) ψ)).2
    (.sup (.finsetSup fun _ _ => d (.inl _) (.inl _) _) (.finsetSup fun i _ => .finsetSup fun c _ => d (.inl _) (.inr (i, c)) _))
  let Φ := v.flags h.toOff
  have base {X} (o : On U X) := Φ.on_away (s := sᶜ) fun i _ => v.off_of _ o i
  have top := Class.inf _ (base h.on.1) (Class.finsetInf (s := s) _ fun i m => Φ.on_far (by simpa) (Φ.on_space i))
  rw [v.corner h.toOff, Flags.corner, ← inf_assoc, inf_right_comm]
  exact (inf_le_inf_right _ e.le).trans <| (Indep.sup_inf (On.indep_compl (Class.inf _ top (base (h.on.2 a b ψ))) (Φ.on_inf Φ.on_one))
    (On.indep_compl (Class.inf _ top (Φ.on_away fun i m => h.off_rel v (mem_compl.1 m))) (Φ.on_inf Φ.on_one))).trans_le
      (sup_le_sup (inf_right_comm ..).le (inf_le_left.trans inf_le_right))

variable (F U L W T mark order τ α n) in
structure Marked : Prop extends Hang F U L W T mark where
  pos : τ.Pos
  ne : mark 0 ≠ mark 1
  root (k) : (∀ c, W.tip c ≠ mark k) ∧ ∀ a, S.bound * (W.load (mark k) a + (2 * ∑ i, order i : ℕ) * τ a) < (T (mark k)).width a
  range_eq (i) : L.range i = if order i = 0 then L.space i else (L.frame i 0).D (L.frame i 1) ((order i : ℝ) • α)
  pair (i) : order i ≠ 0 → L.marks i = univ
  leaf (i k) : (L.frame i k).width ∈ Set.Icc (S.bound • order i • τ) ((n : ℝ) • τ)
  width (v) : (T v).width ≤ (n : ℝ) • τ
  card : Fintype.card V + 4 * Fintype.card I + 2 * ∑ i, order i ≤ n

def Off.leaf (o : L.Off F U) (i) (k : Fin 2) : L.marks i := if h : k ∈ L.marks i then ⟨k, h⟩ else ⟨_, (o.nonempty i).choose_spec⟩

namespace Marked
variable (h : Marked F U L W T mark order τ α n) (e : J ↪ I) (u : Finset (I × Fin 2))

@[simps] def marks : Scalar.Marks (V ⊕ L.Leaf e u) (E ⊕ L.Leaf e u) J :=
  ⟨.inl (mark 0), .inl (mark 1), order ∘ e, fun j => .inr (.inl ⟨j, h.toOff.leaf _ 0⟩), fun j => .inr (.inl ⟨j, h.toOff.leaf _ 1⟩)⟩

theorem marks_range (β j) : (h.marks e u).range (L.twigs W mark e u β) (L.frames T e u) α j = L.range (e j) := by
  rw [h.range_eq, Scalar.Marks.range, colouredForest_space]
  exact ite_congr rfl (fun _ => rfl) fun n => by simp [frames, Off.leaf, h.pair _ n]

theorem marks_fits (d : ∀ c ∈ u, ∀ j, e j ≠ c.1) {O j} (o : O ∈ 𝓝 1) (l : j ≤ ∑ i, order i) :
    ∀ᶠ β in thins G I (Fin 2), (h.marks e u).Fits S.toFrames (L.twigs W mark e u β) (L.frames T e u) O τ j := by
  have sum : j + ∑ j, order (e j) ≤ 2 * ∑ i, order i := two_mul (∑ i, order i) ▸ add_le_add l ((sum_map ..).ge.trans (sum_le_sum_of_subset (subset_univ _)))
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun c => (tendsto_thins i c).eventually (Cell.thin_support o), eventually_all.2 fun k => eventually_all.2 fun a =>
    (((tendsto_pi_nhds.1 (h.tendsto_load e d (.inl (mark k))) a).add_const _).const_mul S.bound).eventually_le_const ((h.root k).2 a)] with β supp load
  refine ⟨h.pos, Sum.inl_injective.ne h.ne, fun {v} m => ?_, fun m => by obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 m; exact supp _ _, fun {j} n => ?_,
    fun m => by obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 m; exact (h.leaf ..).1⟩
  · obtain ⟨k, rfl⟩ : ∃ k, v = .inl (mark k) := Fin.exists_fin_two.2 m
    refine ⟨Sum.forall.2 ⟨fun c => Sum.inl_injective.ne ((h.root k).1 c), fun _ => Sum.inr_ne_inl⟩, fun a => le_trans ?_ (load k a)⟩
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((nsmul_eq_mul _ (τ a)).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 sum) (h.pos a).le))) S.bound_pos.le
  have eq (k) : (h.toOff.leaf (e j) k).1 = k := by simp [Off.leaf, h.pair _ n]
  refine ⟨fun c => ⟨fun m => ?_, by rintro (rfl | rfl) <;> exact mem_map_of_mem _ (mem_univ _)⟩, congrArg (Sum.inl ∘ mark) (eq 0), congrArg (Sum.inl ∘ mark) (eq 1)⟩
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 m
  exact (Fin.exists_fin_two (p := fun k => _ = Sum.inr (Sum.inl ⟨j, h.toOff.leaf _ k⟩ : L.Leaf e u))).1 ⟨c, by rw [Subtype.ext (eq c)]; rfl⟩

end Marked

variable [S.Smooth]

variable (F) in
theorem skoda_face {O : Set G} (o : O ∈ 𝓝 1) : ∃ X : Scalar.Shape G, X.hi.supp ⊆ O ∧ ∀ (J : Type) [Fintype J] [LinearOrder J] (n : ℕ), ∀ ε > 0, ∀ᶠ m in atTop,
    ∀ {I V E : Type} [Fintype I] [DecidableEq I] [Fintype V] [Fintype E] {L : Leaves Ω G P I (Fin 2)} {W : Forest G V E} {U T mark order τ}
      (h : Marked F U L W T mark order τ (τ • X.α m) n) (e : J ↪ I) (u) (a) (b : Option ℕ), (∀ c ∈ u, ∀ j, e j ≠ c.1) → b.getD a ∈ Set.Icc a (∑ i, order i) →
        ∀ k < Fintype.card J, ∀ᶠ p in L.picks F.const, (h.marks e u).Steps (L.twigs W mark e u p.cell) (L.frames T e u) (τ • X.γ m) (τ • X.α m) a ∧
          (h.marks e u).coh (L.twigs W mark e u p.cell) (L.frames T e u) (τ • X.γ m) a b (p.one ∘ e) k ≤
            ε * (L.twigs W mark e u p.cell).unit (L.frames T e u) τ := by
  obtain ⟨X, supp, rule⟩ := S.scalars.skoda _ (inter_mem o S.nhd_mem)
  rw [Set.subset_inter_iff] at supp
  refine ⟨X, supp.1, fun J _ _ n ε pos => (rule J n _ (half_pos pos)).mono fun m rule I V E _ _ _ _ L W U T mark order τ h e u a b d l k lt => ?_⟩
  obtain ⟨O, o, rule, steps⟩ := (rule.and (X.eventually_steps m n)).exists_mem_of_smallSets
  obtain ⟨η, ⟨rule, steps⟩, pη⟩ := ((rule.and steps).and self_mem_nhdsWithin).exists
  have card := h.card
  have pt := h.pos
  refine eventually_one (q := fun β x => (h.marks e u).Steps (L.twigs W mark e u β) _ _ _ _ ∧
    (h.marks e u).coh (L.twigs W mark e u β) _ _ a b (x ∘ e) k ≤ ε * (L.twigs W mark e u β).unit _ _) ?_
  filter_upwards [h.fits e d pη (Sum.forall.2 ⟨h.width, fun _ => (h.leaf ..).2⟩), h.marks_fits e u d o l.2, L.eventually_pos e u] with β f g p
  have sa := steps S.scalars.toSlides supp.2 f g a l.1
  have sb := steps S.scalars.toSlides supp.2 f g b (by cases b <;> simp)
  have mem := h.frames_mem (u := u) e
  have small {ψ} (l : ψ ≤ X.hi) (r : ℝ) : (r • τ • ψ).supp ⊆ S.nhd :=
    (Cell.supp_smul_subset ..).trans ((Cell.supp_scale_subset ..).trans ((Cell.supp_subset l).trans supp.2))
  have power {c} (l : c ≤ b.getD a) (s) : F.const ((h.marks e u).power (L.frames T e u) (τ • X.γ m) c s) := by
    refine F.const_D (mem _) (mem _) (f.sites g.ne) ⟨f.mem _, small (X.γ_le m) _, .trans ?_ (g.peak_le X m l s (.inl rfl))⟩
      ⟨f.mem _, small (X.γ_le m) _, .trans ?_ (g.peak_le X m l s (.inr rfl))⟩ <;>
    exact smul_le_smul_of_nonneg_left (le_add_of_nonneg_left (sum_nonneg fun _ _ => Cell.peak_nonneg _)) S.bound_pos.le
  have sum : ∑ j, order (e j) ≤ ∑ i, order i := (sum_map ..).ge.trans (sum_le_sum_of_subset (subset_univ _))
  have key := (rule _ _ _ _ _ _ a b (by
    have := u.card_le_univ; have := Fintype.card_le_of_embedding e; have := sum_le_card_nsmul univ _ _ fun j _ => (L.marks (e j)).card_le_univ
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, card_univ, smul_eq_mul] at *; omega) f g l.1
    ((add_le_add l.2 sum).trans (by omega)) k lt).eventually (ε := ε / 2 * (L.twigs W mark e u β).unit (L.frames T e u) τ) g f.sites l.1 sa sb
      (Class.finsetInf _ fun v _ => F.const_space (mem v)) (fun j => h.marks_range e u β j ▸ (h.range _).1)
      (fun s => ⟨Twigs.rel_mem _ _ _ fun c _ => const_diag f.toWide mem c, power l.1 s, by cases b; exacts [Class.bot _, power le_rfl s]⟩)
      (by rw [twigs_unit (p := pt)]; exact mul_pos (half_pos pos) (mul_pos (prod_pos fun _ _ => mul_pos (unit_pos _) (G.vol_pos pt)) p))
  rw [← add_mul, add_halves] at key
  exact (general_comp (q := fun x => (h.marks e u).coh (L.twigs W mark e u β) _ _ a b x k ≤ _) e (colouredForest_sites _ _ _ _ _ _ _) (h.marks_range e u β)
    (colouredForest_jets _ _ _ _ _ _ _) key).mono fun _ => .intro sa

variable (F) in
set_option maxHeartbeats 400000 in
theorem skoda {O : Set G} (o : O ∈ 𝓝 1) : ∃ X : Scalar.Shape G, X.hi.supp ⊆ O ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (n : ℕ), ∀ ε > 0, ∀ᶠ m in atTop,
    ∀ {V E : Type} [Fintype V] [Fintype E] {L : Leaves Ω G P I (Fin 2)} {W : Forest G V E} {U T mark order τ} (g), Marked F U L W T mark order τ (τ • X.α m) n →
      ∀ᶠ p in L.picks F.const,
        letI D (a : ℕ) := (T (mark 0)).D (T (mark 1)) ((a : ℝ) • τ • X.γ m)
        letI A (s : Finset I) := joint T ⊓ L.corner p.one s ⊓ D (∑ i ∈ s.erase g, order i)
        letI B (s : Finset I) := (univ.sup fun c => W.diag T c (W.cell c)) ⊔ s.sup (L.thinLeafRelation (T ∘ mark) p.cell)
        (∀ i, joint T ⊓ p.one i ≤ D (order i) ⊔ B {i}) ∧ (∀ s t, s ⊆ t → A s ≤ A t ⊔ B t) ∧
          Regular A B (ε * (∏ v, (T v).unit * G.vol τ) * L.weight p.cell) := by
  refine (skoda_face F o).imp fun X => And.imp_right fun face I _ _ n ε pos => ?_
  have linear (f : Finset I) : LinearOrder f := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨δ, pd, rfl⟩ : ∃ δ > 0, ε = 2 * (Fintype.card I + 1) * δ := ⟨ε / (2 * (Fintype.card I + 1)), by positivity, by field_simp⟩
  filter_upwards [eventually_all.2 fun f : Finset I => face f n δ pd] with m face V E _ _ L W U T mark order τ g h
  have pt := h.pos
  let D (a : Option ℕ) : Ω.Sub Unit := a.elim ⊥ fun a => (T (mark 0)).D (T (mark 1)) ((a : ℝ) • τ • X.γ m)
  let B (p : Pick Ω G I _) (s : Finset I) := (univ.sup fun c => W.diag T c (W.cell c)) ⊔ s.sup (L.thinLeafRelation (T ∘ mark) p.cell)
  let A (p : Pick Ω G I _) (x : Finset I → ℕ) (s) := joint T ⊓ L.corner p.one s ⊓ (D (x s) ⊔ B p s)
  set K := ∏ v, (T v).unit * G.vol τ
  have defects (x : Finset I → ℕ) (y : Finset I → Option ℕ) (s t c) (l : t ⊆ s) (n : c ∉ s) (le : (y (s \ t)).getD (x (s \ t)) ∈ Set.Icc (x (s \ t)) (∑ i, order i))
      (eq : ∀ r ⊆ insert c t, Disjoint (s \ t) r → x (s \ t ∪ r) = x (s \ t) + r.sum order ∧ y (s \ t ∪ r) = (y (s \ t)).map (· + r.sum order)) :
      ∀ᶠ p in L.picks F.const, defect (A p x) (fun s => D (y s) ⊔ B p s) s t c ≤ δ * K * L.weight p.cell := by
    let e := Function.Embedding.subtype (· ∈ insert c t)
    have dis : Disjoint (s \ t) (insert c t) := by simp [n, sdiff_disjoint]
    have sub (r) : Finset.map e r ⊆ insert c t := fun _ => property_of_mem_map_subtype r
    replace eq (r) := eq _ (sub r) (dis.mono_right (sub r))
    filter_upwards [eventually_valid h.countable, face _ h e (L.places (s \ t)) _ _ (fun _ m j => (dis.forall_ne_finset (mem_places.1 m).1 j.2).symm) le _
      (Nat.sub_one_lt (Fintype.card_pos_iff.2 ⟨⟨c, mem_insert_self ..⟩⟩).ne')] with p v ⟨_, coh⟩
    have on (a s i) (n : i ∉ s) := Class.sup _ (v.off_of h.toOff (X := D a) (by cases a; exacts [Class.bot _, h.on.2 ..]) i) (h.off_rel v n)
    refine defect_le (e := e) v h.toOff h.on.1 (fun s i n => ⟨on _ s i n, on _ s i n⟩) l n (attach_map_val ..) ?_
    rw [twigs_unit (p := pt), prod_places, ← mul_assoc] at coh
    refine le_of_eq_of_le ?_ coh
    simp only [Scalar.Marks.coh, colouredForest_joint, colouredForest_rel, inf_places, sup_places, sup_union, sup_map, sup_assoc, Function.comp_def, B, eq, sum_map]
    cases y (s \ t) <;> rfl
  have steps (s : Finset I) (i) (n : i ∉ s) (r : Finset I) : ∀ᶠ p in L.picks F.const,
      joint T ⊓ s.inf L.space ⊓ p.one i ⊓ (D (r.sum order :) ⊔ B p s) ≤ D (r.sum order + order i :) ⊔ B p (insert i s) := by
    filter_upwards [eventually_valid h.countable, face {i} h (.subtype _) (L.places s) (r.sum order) none (fun _ m j => mem_singleton.1 j.2 |>.trans_ne
      (ne_of_mem_of_not_mem (mem_places.1 m).1 n).symm) ⟨le_rfl, sum_le_sum_of_subset (subset_univ _)⟩ 0 (by simp)] with p v k y l
    have le (i) := (v.one i).2.1.trans (v.two i).2.1
    have := SetLike.le_def.1 (k.1 (p.one ·) (fun j => (le j).trans (h.marks_range (.subtype _) _ _ j).ge) (empty_subset univ)) (x := y)
    simp only [colouredForest_joint, colouredForest_rel, inf_places, sup_places, Scalar.Marks.power, sup_empty, sup_bot_eq] at this
    refine mem_of (this ⟨⟨⟨l.1.1, by simpa using (h.range i).2.2.1 (le i l.1.2)⟩, by simpa using l.1.2⟩, l.2⟩) (inf_le_right.trans_eq ?_)
    simp [D, B, frames, sup_assoc, sup_comm (s.sup _)]
  let step (s : Finset I) := (s.erase g).sum order
  have powers := eventually_all.2 fun s => eventually_all.2 fun t => eventually_all.2 fun c => eventually_all.2 fun l => eventually_all.2 fun n =>
    defects (·.sum order) (fun _ => none) s t c l n ⟨le_rfl, sum_le_sum_of_subset (subset_univ _)⟩ fun _ _ d => ⟨sum_union d, rfl⟩
  have layers := eventually_all.2 fun s => eventually_all.2 fun t => eventually_all.2 fun c => eventually_all.2 fun l => eventually_all.2 fun n =>
    eventually_all.2 fun k : g ∉ insert c t => defects step (some <| ·.sum order) s t c l n ⟨sum_le_sum_of_subset (erase_subset ..), sum_le_sum_of_subset (subset_univ _)⟩
      fun _ l d => ⟨by simp only [step, erase_union_distrib, erase_eq_of_notMem (mt (l ·) k), sum_union (d.mono_left (erase_subset ..))], congrArg _ (sum_union d)⟩
  filter_upwards [eventually_valid h.countable, powers, layers, eventually_all.2 fun s => eventually_all.2 fun i => eventually_all.2 fun n =>
    eventually_all.2 (steps s i n)] with p v powers layers steps
  clear * - h pd pt v powers layers steps
  let Φ := v.flags h.toOff
  have mb : Monotone (B p) := fun _ _ l => sup_le_sup_left (sup_mono l) _
  have mt : Monotone (joint T ⊓ L.corner p.one ·) := fun _ _ l => by simp only [v.corner h.toOff]; exact inf_le_inf_left _ (Φ.corner_mono (Φ.one_le.trans Φ.two_le) l)
  have up {s i} (n : i ∉ s) (r) := le_inf (inf_le_left.trans (mt (subset_insert i s))) <| (inf_le_inf_right _ (by
    beta_reduce; erw [v.corner h.toOff, Φ.corner_of_notMem n, inf_assoc (joint T)]; exact inf_le_inf_left _ inf_le_left)).trans (steps s i n r)
  have ma' : Monotone (A p (·.sum order)) := monotone_iff_forall_le_insert.2 fun s i n => by simpa only [A, sum_insert n, add_comm] using up n s
  have ma : Monotone (A p step) := monotone_iff_forall_le_insert.2 fun s i n => by
    by_cases e : i = g
    · simp only [A, step, e, erase_insert_eq_erase]; exact inf_le_inf (mt (subset_insert ..)) (sup_le_sup_left (mb (subset_insert ..)) _)
    simp only [A, step, erase_insert_of_ne e]; rw [Finset.sum_insert fun h => n (Finset.mem_of_mem_erase h), add_comm]; exact up n _
  have nonneg : 0 ≤ δ * K * L.weight p.cell := (mul_pos (mul_pos pd (prod_pos fun _ _ => mul_pos (unit_pos _) (G.vol_pos pt))) (Φ.prod_pos univ)).le
  have reg := Regular.extend (A := A p step) (A' := A p (·.sum order)) (by simpa only [D, Option.elim_none, bot_sup_eq, defect, Regular] using powers) (fun s t c l n => ?_)
    (fun s => inf_le_inf_left _ (sup_le_sup_right (D_anti _ _ (Cell.smul_le_smul (Nat.cast_le.2 (sum_le_sum_of_subset (erase_subset ..))) _)) _)) ma ma' mb nonneg
  · have le (s) : joint T ⊓ L.corner p.one s ⊓ D (step s) ≤ A p step s := inf_le_inf_left _ le_sup_left
    refine ⟨fun i y l => by simpa [D, B] using steps ∅ i (by simp) ∅ ⟨⟨⟨l.1, by simp⟩, l.2⟩, inl (by
      simpa [D, Cell.smul_of_nonpos] using And.intro (mem_finsetInf.1 l.1 (mark 0) (mem_univ _)) (mem_finsetInf.1 l.1 (mark 1) (mem_univ _)))⟩,
      fun s t l => ((le s).trans (ma l)).trans (h.plain v ..), fun s t c l n => le_trans ?_ ((reg s t c l n).trans_eq (by ring))⟩
    exact excess_mono₃ (inf_le_inf (le s) (sup_le_sup_left (sup_mono_fun fun _ _ => le _) _)) (sup_le le_sup_left (Finset.sup_le fun i m =>
      (h.plain v ..).trans (sup_le (le_sup_of_le_right (le_sup_of_le m le_rfl)) (le_sup_of_le_left (mb (erase_subset ..))))))
  have same {s} (n : g ∉ s) : A p step s = A p (·.sum order) s := by simp only [A, step, erase_eq_of_notMem n]
  by_cases m : g ∈ s; swap
  · exact (excess_eq_zero₂.2 (inf_le_left.trans (le_sup_of_le_left (le_sup_of_le_left (same m).le)))).trans_le nonneg
  refine le_trans ?_ (layers s (t.erase g) c ((erase_subset ..).trans l) n (by simpa using ne_of_mem_of_not_mem m n))
  refine excess_le_of_inf (inf_le_inf_left _ (sup_le (le_sup_of_le_left (sup_le inf_le_right le_sup_right)) (Finset.sup_le fun i k => ?_))) fun y k => ?_
  · by_cases e : i = g
    · exact le_sup_of_le_left ((same (by simp [e])).trans_le ((ma' (erase_subset ..)).trans inf_le_right))
    · exact le_sup_of_le_right (le_sup_of_le (mem_erase.2 ⟨e, k⟩) le_rfl)
  obtain ⟨z, a, b⟩ := mem_sup_iff.1 k.2
  exact mem_sup_iff.2 ⟨z, mem_of a (sup_mono (erase_subset ..)), inl ⟨(sub_mem (H := A p step s) k.1.1 (mem_of a (Finset.sup_le fun _ _ => ma (erase_subset ..)))).1, b⟩⟩

end SteinbergForms.Cycle.Split.Leaves
