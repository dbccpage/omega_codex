import Gln.GaussianModel.SteinbergForms.Descent.Words.SecondFactorModules

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Finset Descent
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {K α Λ Λ' J J' : Type} [Fintype K] [DecidableEq K] [Fintype Λ] [Fintype Λ'] [Fintype J] [Fintype J'] [Preorder J] [Preorder J']
  {h s d : ℕ} {Y Y' : α → Diagram Ω (Finset K)} {rest rest' : Set Site} {zone zone' : K → Set Site} {k 𝔽 𝕟 : SubField Ω} {μ B B' ε η size : ℝ}
set_option linter.unusedSectionVars false

theorem IsPres.mul {P : Λ → Pair Ω} {c : Λ → J} {U C} {M : Obj Ω} (p : IsPres P c U C) (m : M.In C) (o : ∀ j, M.In (On (U j)ᶜ)) (a : ∀ x, (P x).Apart M.pair) :
    IsPres (P · |>.mul M.pair) c U C := by
  refine ⟨fun x => (p.mem x).mul m.pair, fun x => (p.off x).mul (o _).pair, ?_, fun x => ?_⟩ <;> simp only [Pair.mul, ← isProduct_inf.finsetSup fun x _ => (a x).top]
  · simp only [(a _).top.rk_inf, Indep.rk_inf (isProduct_inf.indep_finsetSup fun x _ => (a x).top), ← sum_mul]; exact mul_le_mul_of_nonneg_right p.free (rk_nonneg _)
  exact sup_le (inf_le_inf_right _ (p.support x)) (inf_le_inf (le_sup_of_le (b := x) (by simp) le_rfl) M.le)

theorem IsPres.prod {P : Λ → Pair Ω} {Q : Λ' → Pair Ω} {c : Λ → J} {e : Λ' → J'} {U V C} (p : IsPres P c U C) (q : IsPres Q e V C) (o : ∀ x j, (P x).In (On (V j)ᶜ))
    (o' : ∀ y j, (Q y).In (On (U j)ᶜ)) (a : ∀ x y, (P x).Apart (Q y)) : IsPres (fun x : Λ × Λ' => (P x.1).mul (Q x.2)) (Prod.map c e) (fun j => U j.1 ∪ V j.2) C := by
  have i (x) (t : Finset Λ') := isProduct_inf.flip.indep_finsetSup (s := t) fun y _ => (a x y).top
  have key (s : Finset Λ) (t : Finset Λ') : s.sup (P · |>.1) ⊓ t.sup (Q · |>.1) = (s ×ˢ t).sup fun x => ((P x.1).mul (Q x.2)).1 := by
    rw [isProduct_inf.finsetSup fun x _ => i x t, sup_product_left]; exact sup_congr rfl fun x _ => isProduct_inf.flip.finsetSup fun y _ => (a x y).top
  refine ⟨fun _ => (p.mem _).mul (q.mem _), fun x => ?_, ?_, fun x => ?_⟩
  · rw [Set.compl_union]; exact .mul ⟨On.inter (p.off _).1 (o ..).1, On.inter (p.off _).2 (o ..).2⟩ ⟨On.inter (o' ..).1 (q.off _).1, On.inter (o' ..).2 (q.off _).2⟩
  · rw [← univ_product_univ, ← key, Indep.rk_inf (isProduct_inf.indep_finsetSup fun x _ => i x _), sum_product]
    simp only [Pair.mul, (a ..).top.rk_inf, ← sum_mul_sum]; exact mul_le_mul p.free q.free (sum_nonneg (by simp)) (rk_nonneg _)
  exact (sup_le (inf_le_inf (p.support _) (le_sup_of_le (b := x.2) (by simp) le_rfl)) (inf_le_inf (le_sup_of_le (b := x.1) (by simp) le_rfl) (q.support _))).trans
    ((key ..).trans_le (sup_mono fun y => by simp [Prod.le_def]))

namespace Twin
variable {σ : Sample h s d Y rest zone k 𝔽 𝕟 μ B ε η size} (w : Twin B' σ) (a : α) {R S : Finset K}

def _root_.SteinbergForms.ModuleWords.Sample.face (σ : Sample h s d Y rest zone k 𝔽 𝕟 μ B ε η size) (o : ∀ j, σ.pick j ∉ R) (l : S ⊆ R) : Cube.Face K (Fin h × Fin s) :=
  ⟨σ.pick, ∅, R, S, l, by simp, by simpa only [empty_union]⟩

theorem split_eq (o : ∀ j, σ.pick j ∉ R) (l : S ⊆ R) (t) : letI D := (w.cube a).obj ∅ (t.toLeftᶜ.map σ.pick ∪ R) S
    w.split a (σ.face o l) t = D * σ.sections t ∧ D.In (On (σ.sites t.toLeftᶜ)) := by
  have r {j} (m : j ∈ R) := (σ.rest_subset.2 j fun ⟨i, e⟩ => o i (e ▸ m)).trans (σ.mono (empty_subset t.toLeftᶜ))
  have y : ((Y a).obj (t.toLeftᶜ.map σ.pick ∪ R)).In (On (σ.sites t.toLeftᶜ)) := .on ⟨(w.lies a _).1, (w.lies a _).2⟩ (Set.union_subset
    (σ.rest_subset.1.trans (σ.mono (empty_subset _))) (Set.iUnion₂_subset (forall_mem_union.2 ⟨forall_mem_map.2 fun _ => σ.zone_subset,
      fun j m => (σ.x_spec j).2.2.2.1.trans (r m)⟩)))
  exact ⟨(Cube.obj_eq _).trans (by simp only [Sample.face, union_empty]; rfl),
    .of (Class.inf _ (w.obj_eq a _ ▸ y).top (Class.top _)) (Class.sup _ y.rel (Class.finsetSup _ fun j m => On.mono (σ.on_x j) (r (l m))))⟩

theorem coeff_in {M : Mod Ω (Letter h s)} (m : ∀ t, (M t).In (On σ.allᶜ)) (t) : ((σ.sections * M : Mod ..) t).In (On (σ.sites t.toLeftᶜ)ᶜ) :=
  ((σ.sections_off t).on (Set.sdiff_subset_compl ..)).mul ((m t).on (Set.compl_subset_compl.2 (σ.sites_subset _)))

theorem Q_off {t : Finset (Letter h s)} : ∀ j ∈ t, (On (σ.sites t.toLeftᶜ)ᶜ).HasMap (w.Q j) :=
  Sum.rec (fun _ m => w.q_off (σ.sites_subset _) (σ.off (by simpa))) fun _ _ => .zero

theorem solves_mod (e0 : 0 ≤ ε) {D} (e : D = σ.flat a ∨ D = σ.wild a) {i j t} (n : .inl i ∉ insert (.inl j) t) (m : .inl j ∉ t) : letI V := σ.mod D * w.N
    exc ((w.q j * (1 + w.q i)).image (V (insert (.inl i) (insert (.inl j) t))).top) (V t).rel ≤ 2 * ε * (|B| * 2 ^ Fintype.card K + B') * (D.unit * μ ^ (h * s) * w.unit) := by
  let C := σ.sections * w.N; set u := insert (.inl i) (insert (.inl j) t); set g := w.q j * (1 + w.q i)
  have acts : Acts w.Q C := w.acts.mul w.N_acts
  have og : (On (σ.sites u.toLeftᶜ)ᶜ).HasMap g := .comp (w.Q_off (.inl j) (by simp [u])) (.add .one (w.Q_off (.inl i) (by simp [u])))
  have ⟨kN, kQ⟩ := w.N_mem List.mem_cons_self
  have kC (t) : (C t).In k.toClass := (σ.sections_in fun _ _ => (σ.x_spec _).1).mul (kN t)
  have two {A : _ → Ω.Sub Unit} (h : Stable w.Q A) : g.image (A u) ≤ A t := (Lin.Map.image_comp ..).trans_le (((w.q j).image_mono ((Lin.Map.image_add_le ..).trans
    (sup_le (by simpa using h.anti (subset_insert ..)) (h.image n)))).trans (h.image m))
  have key {E : Finset (Letter h s) → Obj Ω} (o : ∀ t, (E t).In (On (σ.sites t.toLeftᶜ))) :
      exc (g.image (E u * σ.sections u * w.N u).top) (E t * σ.sections t * w.N t).rel = exc (g.image (C u).top ⊓ (E u).top) (C t * E t).rel := by
    rw [σ.assoc (o u) (w.N_off u), σ.assoc (o t) (w.N_off t)]
    exact congrArg (exc · _) (image_inf (On.indep_compl (o u).top og).symm (On.indep_compl (o u).top (coeff_in w.N_off u).top).symm)
  obtain ⟨flat, wild⟩ := σ.block_le a t.toRightᶜ (compl_anti (toLeft_subset_toLeft ((subset_insert ..).trans (subset_insert ..)))) (two acts.top)
    (Class.HasMap.image (.comp (kQ (.inl j)) (.add .one (kQ (.inl i)))) (kC u).top) (kC t) (og.image (coeff_in w.N_off u).top) (coeff_in w.N_off t)
  have μ0 := σ.pos; have u0 := w.unit_pos
  have size (t) : μ ^ #t.toLeftᶜ * (C t).dim ≤ μ ^ (h * s) * (B' * w.unit) := by
    grw [Mod.mul_apply, Obj.dim_mul ((σ.sections_off t).on Set.sdiff_subset) (w.N_off t), w.dim_sections a, w.N_le, ← mul_assoc, ← pow_add]; simp
  have one (R) (o : R ∈ ({R | ∀ j, σ.pick j ∉ R} : Finset _)) :
      block (Y a) (u.toLeftᶜ.map σ.pick ∪ R) (t.toLeftᶜ.map σ.pick ∪ R) (g.image (C u).top) (C t) / μ ^ #R ≤ 2 * ε * (μ ^ (h * s) * w.unit) := by
    have x := w.split_eq a (mem_filter.1 o).2 (empty_subset R); have y := w.solves a (z := σ.face (mem_filter.1 o).2 (empty_subset R)) rfl n m
    simp only [Cube.obj, inf_empty, sup_empty, inf_top_eq, sup_bot_eq, ← w.obj_eq] at x
    simp only [Mod.mul_apply, (x _).1] at y
    rw [block, div_div, div_le_iff₀ (mul_pos (Y a).unit_pos (by positivity))]
    exact (key (x · |>.2)).ge.trans (y.trans_eq (by simp [us, Cube.unit, Sample.face, cube]; ring))
  grw [mul_le_mul (le_abs_self B) (sum_le_card_nsmul _ _ _ one) (sum_nonneg fun _ _ => div_nonneg (div_nonneg (exc_nonneg ..) (Y a).unit_pos.le) (by positivity)) (abs_nonneg _),
    nsmul_eq_mul, card_le_univ (filter ..), size t, (excess_mono₃ le_rfl (two acts.rel)).trans (g.excess_image_le₄ (C u).top _), show _ * exc _ _ ≤ _ from size u] at wild
  have lies : D.LiesOn (σ.sites ·.toLeft) := by obtain rfl | rfl := e; exacts [(σ.flat_spec a).1, (σ.wild_spec a).1]
  refine (key (E := (D.obj ·ᶜ)) fun t => toLeft_compl t ▸ ⟨(lies _).1, (lies _).2⟩).trans_le (((div_le_iff₀ D.unit_pos).1 (le_trans ?_ wild)).trans_eq (by simp; ring))
  rw [show uᶜ = u.toLeftᶜ.disjSum t.toRightᶜ by ext (_ | _) <;> simp [u], show tᶜ = t.toLeftᶜ.disjSum t.toRightᶜ by ext (_ | _) <;> simp]
  obtain rfl | rfl := e; exacts [flat, le_rfl]

theorem apart {X : Obj Ω} (o : X.In (On σ.all)) : X.In (Apart w.Φ) := o.mono fun _ _ _ o => On.indep o w.packing.2.2 Set.disjoint_sdiff_right

section
variable {M : Mod Ω (Letter h s)} (m : ∀ t, (M t).In (On σ.allᶜ)) (far : ∀ t, (M t).In (Apart w.Φ)) {F G W : Set (List (Letter h s))}
include far

theorem coeff_apart (t) : ((σ.sections * M : Mod ..) t).In (Apart w.Φ) := (w.apart ((σ.sections_off t).on Set.sdiff_subset)).mul (far t)

include m

theorem packed_eq {V : Mod Ω (Letter h s)} {D : Finset (Letter h s) → Obj Ω} (oV : ∀ t, (V t).In (On σ.all)) (o : ∀ t, (D t).In (On (σ.sites t.toLeftᶜ)))
    (e : ∀ v ∈ W, V v.toFinset = D v.toFinset * σ.sections v.toFinset) (f : F ⊆ W) (g : G ⊆ W) :
    packed w.Φ w.Q F G (V * M) .univ = eval (fun v : Word _ => packed w.Φ w.Q F G (σ.sections * M) {v.1}) (D ·.1.toFinset |>.pair) := by
  have q := (w.N_mem (.tail _ List.mem_cons_self)).2
  have k (U X) : packed w.Φ w.Q F G U X = packed w.Φ w.Q F G U (X ∩ W) := by simp only [packed, wordRelations, Set.inter_assoc, Set.inter_eq_right.2 f, Set.inter_eq_right.2 g]
  have x := packed_eq_sup (s := F) (t := G) (U := V * M) w.packing.1 (fun t => (w.apart (oV t)).mul (far t)) q
  refine x.trans (sup_congr rfl fun v _ => ?_)
  dsimp only; rw [k, k (σ.sections * M)]
  refine packed_mul w.packing.1 (w.coeff_apart far) q ?_ (w.apart ((o _).on (σ.sites_subset _))) ?_ <;> rintro _ ⟨rfl, n⟩
  · rw [Mod.mul_apply, e _ n]; exact σ.assoc (o _) (m _)
  exact ⟨(coeff_in m _).mono fun _ _ _ h => (On.indep_compl (o _).top h).symm, fun j h => (On.indep_compl (o _).top (w.Q_off j (List.mem_toFinset.2 h))).symm⟩

theorem isPres (acts : Acts w.Q M) {C : Class Ω} (l : k.toClass ≤ C) (c : ∀ t, (M t).In C) {f : Finset (Letter h s) → J} {U} (anti : Antitone f)
    (e : ∀ t, U (f t) = σ.sites t.toLeftᶜ) : IsPres (fun v : Word _ => packed w.Φ w.Q F G (σ.sections * M) {v.1}) (f ·.1.toFinset) U C :=
  isPres_packed w.packing.1 (w.coeff_apart far) (w.N_mem (.tail _ List.mem_cons_self)).2 (w.acts.mul acts) anti
    ⟨l w.packing.2.1, fun t => (σ.sections_in fun _ _ => l (σ.x_spec _).1).mul (c t), fun j => l ((w.N_mem List.mem_cons_self).2 j)⟩ fun t =>
      e t ▸ ⟨On.compl w.packing.2.2 (Set.disjoint_sdiff_right.mono_left (σ.sites_subset _)), coeff_in m t, w.Q_off⟩

end

theorem pairing_le {τ : Sample h s d Y' rest' zone' k 𝔽 𝕟 μ B ε η size} (v : Twin B' τ) {b} (j : σ.Joint τ a b) {M : Obj Ω} (m : M.In k.toClass)
    (far : Disjoint (w.priv ∪ w.mark) (v.priv ∪ v.mark)) (x : On (w.priv ∪ w.mark)ᶜ M.top ∧ On w.privᶜ M.rel) (y : On (v.priv ∪ v.mark)ᶜ M.top ∧ On v.privᶜ M.rel)
    (F G F' G') : letI f (D E) := ((packed w.Φ w.Q F G (σ.mod D * w.N) .univ).mul (M.pair.mul (packed v.Φ v.Q F' G' (τ.mod E * v.N) .univ))).dim / (D.unit * E.unit)
      f (σ.wild a) (τ.wild b) ≤ f (σ.flat a) (τ.flat b) := by
  have side {Y : α → _} {rest zone} {σ : Sample (K := K) h s d Y rest zone k 𝔽 𝕟 μ B ε η size} (w : Twin B' σ) (x : On (w.priv ∪ w.mark)ᶜ M.top ∧ On w.privᶜ M.rel) (F G) :
      ∃ P : Word (Letter h s) → Pair Ω, IsPres P (·.1.toFinsetᶜ) (σ.sites ·.toLeft) k.toClass ∧ (∀ v, (P v).In (On (w.priv ∪ w.mark)) ∧ (P v).Apart M.pair) ∧
        ∀ D, D.LiesOn (σ.sites ·.toLeft) → packed w.Φ w.Q F G (σ.mod D * w.N) .univ = eval P (D.obj ·.1.toFinsetᶜ |>.pair) := by
    have n := (w.N_mem (.tail _ List.mem_cons_self)).1
    refine ⟨_, w.isPres (F := F) (G := G) w.N_off n w.N_acts le_rfl (w.N_mem List.mem_cons_self).1 compl_anti (congrArg σ.sites <| toLeft_compl ·), fun v => ?_, fun D o =>
      w.packed_eq (W := .univ) (D := (D.obj ·ᶜ)) w.N_off n (σ.mod_on o) (fun t => toLeft_compl t ▸ ⟨(o _).1, (o _).2⟩) (fun _ _ => rfl) (by simp) (by simp)⟩
    have p := On.mono w.packing.2.2 Set.sdiff_subset; have s (t) := (σ.sections_off t).on (Set.sdiff_subset.trans w.subset)
    have o := packed_mem (K := On (w.priv ∪ w.mark)) (s := F) (t := G) (F := {v.1}) (U := σ.sections * w.N) (On.inl p) fun _ _ =>
      ⟨((s _).on Set.subset_union_left).mul ((w.N_on _).on Set.sdiff_subset), fun j _ => On.inl (w.Q_on j)⟩
    exact ⟨o, On.indep_compl o.1 x.1, On.indep_compl o.2 x.1,
      On.indep_compl (Class.pack _ p (src_mem fun t => Class.inf _ (s t).top (On.mono (w.N_top t) Set.sdiff_subset))) x.2⟩
  obtain ⟨P, p, oP, eP⟩ := side w x F G; obtain ⟨Q, q, oQ, eQ⟩ := side v y F' G'; clear side
  have sw (S) := (σ.sites_subset S).trans w.subset; have sv (S) := (τ.sites_subset S).trans v.subset
  have m₁ (S) : M.In (On (σ.sites S)ᶜ) := ⟨On.mono x.1 fun _ n h => n (.inl (sw S h)), On.mono x.2 (Set.compl_subset_compl.2 (sw S))⟩
  have m₂ (S) : M.In (On (τ.sites S)ᶜ) := ⟨On.mono y.1 fun _ n h => n (.inl (sv S h)), On.mono y.2 (Set.compl_subset_compl.2 (sv S))⟩
  have o₁ (u S) := (oP u).1.on (far.mono_right ((sv S).trans Set.subset_union_left)).subset_compl_right
  have o₂ (u S) := ((oQ u).1.on (far.mono_left ((sw S).trans Set.subset_union_left)).subset_compl_left).mul (m₁ S).pair
  have key {D E : Diagram Ω _} (d : D.LiesOn (σ.sites ·.toLeft)) (e : E.LiesOn (τ.sites ·.toLeft)) :
      (packed w.Φ w.Q F G (σ.mod D * w.N) .univ).mul (M.pair.mul (packed v.Φ v.Q F' G' (τ.mod E * v.N) .univ)) =
        eval (fun x : _ × _ => (P x.1).mul ((Q x.2).mul M.pair)) fun x => ((D.mul E).obj (x.1.1.toFinsetᶜ, x.2.1.toFinsetᶜ)).pair := by
    rw [eP D d, eQ E e, Pair.mul_comm M.pair, (eval_mul (P := Q) (D := (E.obj ·.1.toFinsetᶜ |>.pair))
      (fun u => (q.off u).apart (e _)) (oQ · |>.2) fun u => ((m₂ _).pair.apart (show (E.obj u.1.toFinsetᶜ).pair.In _ from e _)).symm).1]
    replace d (S) : (D.obj S).pair.In (On (σ.sites S.toLeft)) := d S
    replace e (S) : (E.obj S).pair.In (On (τ.sites S.toLeft)) := e S
    exact eval_mul_eval (fun u => (p.off u).apart (d _)) (fun u => ((q.off u).mul (m₂ _).pair).apart (e _)) fun u u' =>
      ⟨((((oQ u').1.on far.subset_compl_left).apart (oP u).1).mul (oP u).2.symm).symm, (o₁ ..).apart (e _), ((o₂ ..).apart (d _)).symm,
        (Pair.In.on (d _) (far.mono ((sw _).trans Set.subset_union_left) ((sv _).trans Set.subset_union_left)).subset_compl_right).apart (e _)⟩
  dsimp only; rw [key (σ.wild_spec a).1 (τ.wild_spec b).1, key (σ.flat_spec a).1 (τ.flat_spec b).1]
  exact j (p.prod (q.mul m (fun _ => m₂ _) (oQ · |>.2)) (fun _ _ => o₁ ..) (fun _ _ => o₂ ..) fun u u' =>
    ((((oQ u').1.on far.subset_compl_left).apart (oP u).1).mul (oP u).2.symm).symm)

end Twin
end SteinbergForms.ModuleWords
