import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.SitePermutations

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Twigs Equiv Set
open GaussianFoundations.Nullstellensatz (FlatExt)
open Function (update update_apply update_self update_injective update_eq_iff comp comp_def Injective not_injective_iff)
open GaussianFoundations.Laurent (Op Products)

variable {K N Ω : Lin} [Tensor K] {J γ : Type} [Preorder J] [Fintype J] [DecidableEq J] {q m : ℕ} {ε : ℝ} {L : Layout K J} {g : Fin q → Perm Site} {H R V : Set Site}

def gens [Sited Ω] [Sited N] (j : SitedFieldEmbedding Ω N) (A : Set Site) (s : Set (Op N)) (V : Set Site) : Set (Op N) :=
  {x | (∃ c : Op Ω, On V c.graph ∧ c.map j.toHom = x) ∨ ∃ h : Perm Site, h '' A ⊆ V ∧ ∃ a ∈ s, h • a = x}

def entries (f : γ → Rep N J) (s : Set γ) : Set (Op N) := {x | ∃ i ∈ s, ∃ v' v, (f i).f v' v = x}

def Swapped [Sited Ω] [Sited N] (j : SitedFieldEmbedding Ω N) (R : Set (Op N)) : Prop := ∀ (g : Perm Site) {H : Set Site} {s}, H.Countable → (∀ x ∈ H, g x = x) → s ⊆ R → s.Finite →
  ∃ θ : Op Ω, IsUnit θ ∧ On Hᶜ θ.graph ∧ ∀ a ∈ s, θ.map j.toHom * a = g • a * θ.map j.toHom

structure MatrixModel (q m : ℕ) (ε : ℝ) (L : Layout K J) where
  N : Lin
  [sited : Sited N]
  j : SitedFieldEmbedding (Star K) N
  flat : FlatExt j
  f : Fin q → Rep N J
  liesOn (i) : (f i).LiesOn (L.U · ∩ L.shared)
  sum (i) : ∑ v, (f i).f v v = 1
  comm {i l} {g h : Perm Site} : i ≠ l → Disjoint (g '' L.shared) (h '' L.shared) → ∀ a b u v, Commute (g • (f i).f a b) (h • (f l).f u v)
  swaps {V : Set Site} : V.Countable → Swapped j (gens j L.shared (entries f univ) V)
  good (i) {V : Set Site} {α : Type} [Finite α] {X Y : N.Sub α} {x y} : V.Countable → Disjoint L.shared V →
    Depth (Subring.closure (gens j L.shared (entries f {i}ᶜ) V)) x X → Depth (Subring.closure (gens j L.shared (entries f {i}ᶜ) V)) y Y → x + y + Nat.card α ≤ m →
      ∑ t, L.c t * exc (turn (value (f i).f ((L.C t).map fun c => (star c).map j.toHom)).graph X) Y ≤ ε

attribute [instance] MatrixModel.sited

variable {P : L.Power g R m ε} {s : γ → Matrix (Fin q → J) (Fin q → J) (Op (Star K))} (T : Twist L g P.H s)

def Twist.t (i : Fin q) := T.τ * g i

open Classical in
def Twist.e (i : Fin q) (v' v : J) := if v ≤ v' then T.b i v' * T.a i v else 0

theorem Twist.on_e (i v' v) : On (T.W i ∪ T.t i '' (L.U v' ∩ L.shared)) (T.e i v' v).graph := by unfold e; split; exacts [T.step i ‹_›, op_zero]

theorem factorHom_adm [Sited Ω] {U : (Fin q → J) →o Set Site} (i) {C : Matrix J J (Op Ω)} (h : ∀ v' w, (¬w i ≤ v' → C v' (w i) = 0) ∧ On (U w)ᶜ (C v' (w i)).graph) :
    factorHom i C ∈ adm U := fun w' w => by
  rw [factorHom_apply, onFactor, Matrix.of_apply]; split; exacts [⟨fun n => (h ..).1 fun l => n fun k => by grind, (h ..).2⟩, by simp]

structure Twisted where
  H : Set Site
  A : Acting P.liesOn P.pos H
  x : Fin q → J → J → Op A.N
  countable : H.Countable
  sub (i) : T.W i ⊆ H
  hid (i) : Disjoint H (T.t i '' L.shared)
  out (n w' w) : On Hᶜ (T.τ • s n w' w).graph
  rel (i v' v) : (factorHom i (.single v' v (T.e i v' v)), x i v' v) ∈ A.Rel

instance [Complete K] [IsRich K] : Nonempty (Twisted T) := by
  have c := P.countable.union (countable_iUnion T.countable)
  obtain ⟨A⟩ := nonempty_acting (o := P.liesOn) (p := P.pos) c fun w => union_subset_union_right _ (iUnion_mono fun i => T.U_subset ..)
  have h i v' v := factorHom_adm (U := L.piU g P.H) i (C := .single v' v (T.e i v' v)) fun u w => by
    simp only [Matrix.single_apply, Twist.e]; split_ifs with a l <;> try simp
    obtain ⟨rfl, rfl⟩ := a
    exact ⟨(absurd l ·), op_mul (On.mono (by simpa using (T.off i (update w i v')).2) (compl_subset_compl.2 ((L.piU g P.H).mono (le_update_self_iff.2 l)))) (T.off i w).1⟩
  exact ⟨_, A, _, c, fun _ => subset_union_of_subset_right (subset_iUnion ..) _, T.hidden, T.visible, fun i v' v => A.rel_iff.2 ⟨h i v' v, rfl⟩⟩

namespace Twisted

variable {T} (M : Twisted T)

def ρ (i : Fin q) : Rep M.A.N J := ⟨M.x i, fun n => M.A.unique (M.rel ..) (zero_mem _) (by simp [Twist.e, n]),
  fun a b => M.A.unique (mul_mem (M.rel ..) (M.rel ..)) (M.rel ..) (by simp [← map_mul, Twist.e, a, b, a.trans b, mul_assoc, ← mul_assoc (T.a _ _), (T.inv _ _).1]),
  fun _ _ n => M.A.unique (mul_mem (M.rel ..) (M.rel ..)) (zero_mem _) (by simp [← map_mul, n])⟩

def f (i : Fin q) := (M.ρ i).map (MulSemiringAction.toRingHom _ _ (T.t i)⁻¹)

theorem liesOn (i) : (M.f i).LiesOn (L.U · ∩ L.shared) := fun v' v => by
  simpa [f, ρ, image_image] using on_smul (M.A.on (M.rel i v' v) (factorHom_mem (single_entry (On.mono (T.on_e ..) (union_subset_union_left _ (M.sub i)))))) (T.t i)⁻¹

theorem sum (i) : ∑ v, (M.f i).f v v = 1 := by
  have := M.A.unique (sum_mem (t := .univ) fun v _ => M.rel i v v) (one_mem _) (by simp [Prod.fst_sum, ← map_sum, Twist.e, (T.inv _ _).2, Matrix.sum_single_one])
  simpa [Prod.snd_sum, f, ρ, Finset.smul_sum] using congrArg ((T.t i)⁻¹ • ·) this

theorem rep (i) {h : Perm Site} (k : Disjoint M.H (h '' L.shared)) (v' v) : ∃ c : Op (Star K), On (T.W i ∪ h '' L.shared) c.graph ∧
    (factorHom i (.single v' v c), h • (M.f i).f v' v) ∈ M.A.Rel := by
  obtain ⟨p, fix, go⟩ := exists_perm_glue (h * (T.t i)⁻¹) M.countable (L.countable_shared.image (T.t i)) (M.hid i) (by simpa [image_image] using k)
  refine ⟨_, On.mono (on_smul (T.on_e i v' v) p) ?_, ?_⟩
  · rintro _ ⟨y, m | ⟨y, m, rfl⟩, rfl⟩; exacts [.inl (by rwa [fix y (M.sub i m)]), .inr ⟨y, m.2, by simp [go _ ⟨y, m.2, rfl⟩]⟩]
  convert M.A.smul fix (M.rel i v' v) using 2
  · rw [factorHom_map _ _ _ (smul_zero p)]; exact congrArg _ (Matrix.map_single v' v _ (MulSemiringAction.toRingHom _ _ p)).symm
  exact (mul_smul ..).symm.trans (smul_congr (M.A.on (M.rel ..) (factorHom_mem (single_entry (On.mono (T.on_e ..) (by grw [M.sub, inter_subset_right]))))) go).symm

theorem gen {V s a} {p : Perm Site} (k : Disjoint M.H (p '' V)) : a ∈ gens M.A.j L.shared (entries M.f s) V →
    ∃ c : Op (Star K), On (p '' V) c.graph ∧ (Matrix.scalar _ c, p • a) ∈ M.A.Rel ∨
      ∃ i ∈ s, ∃ v' v, On (T.W i ∪ p '' V) c.graph ∧ (factorHom i (.single v' v c), p • a) ∈ M.A.Rel := by
  rintro (⟨c, o, rfl⟩ | ⟨h, l, _, ⟨i, m, v', v, rfl⟩, rfl⟩)
  · exact ⟨_, .inl ⟨on_smul o p, op_map_smul M.A.j p c ▸ M.A.scalar (On.compl (on_smul o p) k)⟩⟩
  replace l : (p * h) '' L.shared ⊆ p '' V := (image_comp p h _).trans_le (image_mono l)
  obtain ⟨c, o, r⟩ := M.rep i (k.mono_right l) v' v
  exact ⟨c, .inr ⟨i, m, v', v, On.mono o (by grw [l]), mul_smul p h ((M.f i).f v' v) ▸ r⟩⟩

theorem comm {i l} {a b : Perm Site} (n : i ≠ l) (k : Disjoint (a '' L.shared) (b '' L.shared)) (v' v u' u) : Commute (a • (M.f i).f v' v) (b • (M.f l).f u' u) := by
  have c := M.countable
  obtain ⟨p, off⟩ := Site.exists_disjoint ((L.countable_shared.image a).union (L.countable_shared.image b)) c
  rw [image_union, disjoint_union_right, ← image_comp, ← image_comp] at off
  obtain ⟨c, o, r⟩ := M.rep i (h := p * a) off.1 v' v; obtain ⟨c', o', r'⟩ := M.rep l (h := p * b) off.2 u' u
  have := M.A.unique (mul_mem r r') (mul_mem r' r) (commute_factorHom n fun _ _ _ _ => commute (single_entry o _ _) (On.compl (single_entry o' _ _)
    (((T.apart n).union_right (off.2.mono_left (M.sub i))).union_left ((off.1.mono_left (M.sub l)).symm.union_right
      (by rwa [image_comp, image_comp, disjoint_image_iff p.injective])))))
  exact MulAction.injective p (by simpa [mul_smul] using this)

theorem swaps [Complete K] [IsRich K] (v : V.Countable) : Swapped M.A.j (gens M.A.j L.shared (entries M.f univ) V) := fun h Z s z fix l fin => by
  have c := M.countable
  obtain ⟨p, off⟩ := Site.exists_disjoint ((v.union z).union ((v.union z).image h)) c
  rw [image_union, disjoint_union_right] at off
  obtain ⟨h', stay, go⟩ := exists_perm_glue (p * h * p⁻¹) c ((v.union z).image p) off.1 (by simpa [image_image] using off.2)
  have := fin.to_subtype
  choose C o r using fun a : s => show ∃ C, (∀ w' w, On (M.H ∪ p '' V) (C w' w).graph) ∧ (C, p • a.1) ∈ M.A.Rel by
    obtain ⟨c, ⟨o, r⟩ | ⟨i, -, _, _, o, r⟩⟩ := M.gen (off.1.mono_right (image_mono subset_union_left)) (l a.2)
    exacts [⟨_, diagonal_entry fun _ => On.inr o, r⟩, ⟨_, factorHom_mem (single_entry (On.mono o (by grw [M.sub]))), r⟩]
  obtain ⟨θ, u, on, sw⟩ := exists_swap h' (fun p : _ × _ × _ => C p.1 p.2.1 p.2.2) (c.union (z.image p)) (by
    rintro y (m | ⟨y, m, rfl⟩); exacts [stay y m, by simp [go _ ⟨y, .inr m, rfl⟩, fix y m]])
  refine ⟨p⁻¹ • θ, u.map (MulSemiringAction.toRingHom _ _ p⁻¹), On.mono (on_smul on _) (by rintro _ ⟨y, n, rfl⟩ m; exact n (.inr ⟨_, m, by simp⟩)), fun a m => ?_⟩
  have s := M.A.scalar (On.mono on (compl_subset_compl.2 subset_union_left))
  have := M.A.unique (mul_mem s (r ⟨a, m⟩)) (mul_mem (M.A.smul stay (r ⟨a, m⟩)) s) (Matrix.ext fun w' w => by simpa using sw (⟨a, m⟩, w', w))
  rw [smul_congr (M.A.on (r _) (o _)) fun y m => go y (image_mono subset_union_left m)] at this
  exact MulAction.injective p (by simpa [mul_smul, op_map_smul] using this)

theorem lift {i n} {α : Type} [Finite α] {X : M.A.N.Sub α} {p : Perm Site} (off : Disjoint M.H (p '' V)) (far : Disjoint (T.W i ∪ T.t i '' L.shared) (p '' V))
    (depth : Depth (Subring.closure (gens M.A.j L.shared (entries M.f {i}ᶜ) V)) n X) : ∃ X', M.A.b X' = perm p X ∧
      Depth (Dg.op P.liesOn P.pos '' {C | Ignores i (g i '' L.shared) C.1}) n X' ∧
        ∀ {C} (h : factorHom i C ∈ _), (∀ v' v, On (T.W i ∪ T.t i '' L.shared) (C v' v).graph) → kept (Dg.op P.liesOn P.pos ⟨_, h⟩) X' := by
  let S := T.W i ∪ T.t i '' L.shared
  let 𝓘 : Subring (Matrix (Fin q → J) (Fin q → J) (Op (Star K))) := (ops (On Sᶜ)).matrix ⊓ .centralizer (factorHom i '' {C | ∀ v' v, On S (Op.graph (C v' v))})
  have ring : Subring.closure (gens M.A.j L.shared (entries M.f {i}ᶜ) V) ≤
      ((M.A.Rel ⊓ 𝓘.comap (.fst ..)).map (.snd ..)).comap (MulSemiringAction.toRingHom _ _ p) := Subring.closure_le.2 fun a m => by
    obtain ⟨c, ⟨o, r⟩ | ⟨l, n, _, _, o, r⟩⟩ := M.gen off m
    · refine ⟨_, ⟨r, diagonal_entry fun _ => On.compl o far, forall_mem_image.2 fun C h => Matrix.ext fun w' w => ?_⟩, rfl⟩
      simpa using (commute (factorHom_mem h w' w) (On.compl o far)).eq
    replace o := On.compl o (((T.apart (Ne.symm n)).union_left ((M.hid i).mono_left (M.sub l)).symm).union_right far)
    exact ⟨_, ⟨r, factorHom_mem (single_entry o), forall_mem_image.2 fun C h =>
      commute_factorHom (Ne.symm n) fun _ _ _ _ => commute (h _ _) (single_entry o _ _)⟩, rfl⟩
  obtain ⟨X', h, rfl⟩ := depth.lift (t := Dg.op P.liesOn P.pos '' {C | C.1 ∈ 𝓘}) ((perm p⁻¹).comp M.A.b).toHom fun a m => by
    obtain ⟨⟨C, _⟩, ⟨r, m⟩, rfl⟩ := ring m; obtain ⟨h, e⟩ := M.A.rel_iff.1 r
    exact ⟨_, ⟨⟨C, h⟩, m, rfl⟩, Op.graph_inj.1 (by simpa [← perm_mul] using congrArg (fun x => perm p⁻¹ x.graph) e)⟩
  obtain ⟨X'', h', e⟩ := h.lift (t := Dg.op P.liesOn P.pos '' {C | Ignores i (g i '' L.shared) C.1}) (.id _) (forall_mem_image.2 fun C m =>
    ⟨_, ⟨C, ignores_of_commute (fun _ _ => m.2 _ ⟨_, single_entry op_one, rfl⟩) fun _ _ => On.mono (m.1 _ _) (compl_subset_compl.2 (T.shared i)), rfl⟩, Op.graph_inj.1 (by simp)⟩)
  exact ⟨X', by simp [← perm_mul], e ▸ h', fun _ o => h.mem (forall_mem_image.2 fun C m => kept_graph (.map (Subtype.ext (m.2 _ ⟨_, o, rfl⟩)) _))⟩

theorem rel_value (i n) : (factorHom i (.diagonal (T.b i) * (L.C n).map (fun c => star (g i • c)) * .diagonal (T.a i)),
    T.t i • value (M.f i).f ((L.C n).map fun c => (star c).map M.A.j.toHom)) ∈ M.A.Rel := by
  have scal (c : Op (Star K)) : Matrix.scalar (Fin q → J) c = factorHom i (.scalar J c) := by
    ext1; simp only [factorHom_apply, onFactor, Matrix.of_apply, Matrix.scalar_apply, Matrix.diagonal_apply, funext_iff]; grind
  have vis (v' v) : On M.Hᶜ (T.t i • star (L.C n v' v)).graph := On.compl (on_smul (by simpa using L.on_shared n v' v) _) (M.hid i)
  convert sum_mem (t := .univ) fun v' _ => sum_mem (t := .univ) fun v _ => mul_mem (M.rel i v' v) (M.A.scalar (vis v' v)) using 1
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_mul, Prod.snd_mul]
  · simp only [scal, ← map_mul, ← map_sum]; congr 1; ext1 v' v
    by_cases l : v ≤ v' <;> simp [Matrix.sum_apply, Matrix.single_apply, ite_and, Twist.e, l, -Op.mapHom_apply]
    exacts [by simp only [mul_assoc, Twist.t, mul_smul, T.swap]; simp only [Op.mapHom_apply, op_map_smul], by simp [L.C_zero n l, -Op.mapHom_apply]]
  simp [value, Finset.smul_sum, f, ρ, op_map_smul]

theorem good (i) {α : Type} [Finite α] {X Y : M.A.N.Sub α} {x y} (v : V.Countable) (k : Disjoint L.shared V)
    (dx : Depth (Subring.closure (gens M.A.j L.shared (entries M.f {i}ᶜ) V)) x X) (dy : Depth (Subring.closure (gens M.A.j L.shared (entries M.f {i}ᶜ) V)) y Y)
    (le : x + y + Nat.card α ≤ m) : ∑ t, L.c t * exc (turn (value (M.f i).f ((L.C t).map fun c => (star c).map M.A.j.toHom)).graph X) Y ≤ ε := by
  obtain ⟨p, fix, off⟩ : ∃ p : Perm Site, (∀ y ∈ L.shared, p y = T.t i y) ∧ Disjoint M.H (p '' V) :=
    let ⟨p, fix, off⟩ := exists_perm_disjoint (L.countable_shared.image (T.t i)) (v.image (T.t i)) M.countable (M.hid i)
    ⟨p * T.t i, fun y m => fix _ ⟨y, m, rfl⟩, by rwa [← image_comp] at off⟩
  have far := (off.mono_left (M.sub i)).union_left (image_congr fix ▸ (disjoint_image_iff p.injective).2 k)
  have dg {u : J → Op (Star K)} (o : ∀ w, On (L.piU g P.H w)ᶜ (u (w i)).graph) := factorHom_adm (U := L.piU g P.H) i (C := .diagonal u) fun v' w => by
    rw [Matrix.diagonal_apply]; split; exacts [by subst v'; simp [o], by simp]
  let a : adm (L.piU g P.H) := ⟨_, dg fun w => (T.off i w).1⟩
  let b : adm (L.piU g P.H) := ⟨_, dg fun w => (T.off i w).2⟩
  have ab : a * b = 1 ∧ b * a = 1 := by constructor <;> apply Subtype.ext <;> simp [a, b, ← map_mul, T.inv]
  obtain ⟨X', ex, dx, kx⟩ := M.lift off far dx; obtain ⟨Y', ey, dy, ky⟩ := M.lift off far dy
  choose h q using fun n => M.A.rel_iff.1 (M.rel_value i n)
  refine (Finset.sum_congr rfl fun n _ => congrArg (L.c n * ·) ?_).trans_le (P.good i (fun n => a * ⟨_, h n⟩ * b) (fun n => ?_) dx dy le)
  · rw [← (perm p).excess_hom_eq, map_turn, ← Op.graph_smul, smul_congr (value_mem (fun v' v => On.mono (M.liesOn i v' v) inter_subset_right)
      fun v' v => by simpa using L.on_shared n v' v) fix, ← q, ← ex, ← ey, Op.graph_map, ← map_turn, Emb.excess_hom_eq, RingHom.map_mul _ _ b, RingHom.map_mul _ a]
    exact (quotRank_turn_conj_graph (map_mul_eq_one _ ab.1) (map_mul_eq_one _ ab.2) ⟨kx _ (diagonal_entry (T.on i · |>.1)), kx _ (diagonal_entry (T.on i · |>.2))⟩
      ⟨ky _ (diagonal_entry (T.on i · |>.1)), ky _ (diagonal_entry (T.on i · |>.2))⟩).symm
  simp only [Subring.coe_mul, a, b, ← map_mul (factorHom i)]; refine congrArg (onFactor i) (Matrix.ext fun _ _ => ?_)
  simp [mul_assoc, ← mul_assoc (T.a _ _), T.inv]

theorem rank (n) (mem : s n ∈ adm (L.piU g P.H)) : ‖value (arrows fun i w' w => g i • (M.f i).f w' w) ((s n).map (·.map M.A.j.toHom))‖ = P.V.rank (s n) / P.V.total := by
  have dg {u : (Fin q → J) → Op (Star K)} (o : ∀ w, On (L.piU g P.H w)ᶜ (u w).graph) : .diagonal u ∈ adm (L.piU g P.H) := fun w' w => by
    rw [Matrix.diagonal_apply]; split; exacts [by subst w'; simp [o], by simp]
  let a : adm (L.piU g P.H) := ⟨_, dg fun w => (T.off' w).1⟩
  let b : adm (L.piU g P.H) := ⟨_, dg fun w => (T.off' w).2⟩
  have ab : Dg.op P.liesOn P.pos a * Dg.op P.liesOn P.pos b = 1 := map_mul_eq_one _ (Subtype.ext (by simp [a, b, T.inv']))
  have arr w' w : (Matrix.single w' w (arrows T.e w' w), arrows M.x w' w) ∈ M.A.Rel := by
    convert list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => M.rel i (w' i) (w i)) using 1
    exact Prod.ext (by simp [fst_prod, prod_factorHom, arrows]) (by simp [snd_prod, arrows])
  have := M.A.unique (sum_mem (t := .univ) fun w' _ => sum_mem (t := .univ) fun w _ => mul_mem (arr w' w) (M.A.scalar (M.out n w' w)))
    (M.A.rel_iff.2 ⟨(b * ⟨_, mem⟩ * a).2, rfl⟩) (Matrix.ext fun w' w => by
      by_cases l : w ≤ w' <;> simp [Prod.fst_sum, Matrix.sum_apply, Matrix.single_apply, ite_and, a, b]
      exacts [by simpa only [arrows, Twist.e, l _, ↓reduceIte] using T.swap' n w' w, by simp [(mem w' w).1 l]])
  rw [← Dg.norm_op (o := P.liesOn) (p := P.pos) ⟨_, mem⟩, ← op_norm_smul T.τ, ← norm_conj ab, ← RingHom.map_mul, ← RingHom.map_mul, ← op_norm_map M.A.b]
  exact congrArg _ (.trans (by simp [Prod.snd_sum, value, Finset.smul_sum, arrows, List.smul_prod', comp_def, f, ρ, Twist.t, mul_smul, op_map_smul]) this)

end Twisted

theorem Layout.Power.exists_model [Complete K] [IsRich K] [Countable γ] (P : L.Power g R m ε)
    (d : Pairwise fun i l => Disjoint (g i '' (L.rest ∪ L.shared)) (g l '' (L.rest ∪ L.shared))) (mem : ∀ n, s n ∈ adm (L.piU g P.H)) :
    ∃ M : MatrixModel q m ε L, ∀ n, ‖value (arrows fun i w' w => g i • (M.f i).f w' w) ((s n).map (·.map M.j.toHom))‖ = P.V.rank (s n) / P.V.total :=
  let M := Classical.arbitrary (Twisted (nonempty_twist P.countable (P.disjoint.mono_right subset_union_right) d mem).some)
  ⟨⟨M.A.N, M.A.j, M.A.flat, M.f, M.liesOn, M.sum, M.comm, M.swaps, fun i => M.good i⟩, fun n => M.rank n (mem n)⟩

end SteinbergForms.Descent
