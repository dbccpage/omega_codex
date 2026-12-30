import Gln.GaussianModel.SteinbergForms.Descent.Words.CokernelFormulas

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Finset Descent
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {K α : Type} [Fintype K] [DecidableEq K] {h s : ℕ} {π : LetterRoles (Letter h s)} {Y : α → Diagram Ω (Finset K)} {rest : Set Site}
  {zone : K → Set Site} {k 𝔽 𝕟 : SubField Ω} {μ B B' ε η δ n : ℝ} {σ : Sample h s π.d Y rest zone k 𝔽 𝕟 μ B ε η n} (w : Twin B' σ) (a : Fin (π.d + 1) → α)
  (limit : ℕ → Obj Ω) (ul : ℕ → ℝ)
set_option linter.unusedSectionVars false

def Obj.mod (X : Obj Ω) (ρ : Ω.Sub Unit) : Obj Ω := ⟨X.top, X.rel ⊔ X.top ⊓ ρ, sup_le X.le inf_le_left⟩

variable (π B') in
def LetterRoles.bound : ℝ := B' + ((1 + (h * s + 2 * π.d)) ^ π.d + 1) + 2 ^ h

variable (K h s B B') in
def loss : ℝ := Fintype.card K + 2 + 2 * (|B| * 2 ^ Fintype.card K + B') + 4 * Nat.card (Word (Letter h s))

namespace Twin

variable (δ) in
structure Ready : Prop where
  standard : π.Standard
  le : k.toClass ≤ 𝔽.toClass
  many : 2 * π.d + h * s ≤ Fintype.card K
  numbers : 0 ≤ ε ∧ 0 ≤ B' ∧ 1 ≤ n ∧ η ≤ δ ∧ δ ≤ 1 ∧ loss K h s B B' * ε ≤ δ
  rank_le (b : α) (S : Finset K) : (Y b).rank S ≤ μ ^ #S * (1 + #S) ^ π.d
  limit_spec : 0 < ul 0 ∧ On w.priv (limit 0).top ∧ On (w.priv ∪ w.mark) (limit 0).rel ∧ (limit 0).In 𝔽.toClass ∧ (limit 0).dim ≤ B' * ul 0
  merge (b : Fin (π.d + 1)) (S : Finset K) (m : ℕ) (R : Obj Ω) (X : Ω.Sub Unit) : #S + b + 1 = h * s + m → On (w.priv ∪ w.mark)ᶜ R.top → On w.privᶜ R.rel →
    On (w.priv ∪ w.mark)ᶜ X → X ≤ R.rel → letI T := (toLeft {π.j})ᶜ
      |(((Y (a b)).obj S * .of w.X.space (w.X.rel T)).mod w.ρ * R).dim / ((Y (a b)).unit * μ ^ #S * (w.u * w.X.μ ^ #T)) - (limit m * R).dim / ul m| ≤ ε * exc R.top X

namespace Ready
variable {w a limit ul} (r : w.Ready δ a limit ul)
include r

theorem small : ε ≤ δ ∧ 2 * ε ≤ δ ∧ (Fintype.card K + 2) * ε ≤ δ ∧ 2 * ε * (|B| * 2 ^ Fintype.card K + B') ≤ δ ∧ 4 * Nat.card (Word (Letter h s)) * ε ≤ δ := by
  have ⟨e, b, _, _, _, l⟩ := r.numbers
  have : 0 ≤ Fintype.card K * ε ∧ 0 ≤ ε * (|B| * 2 ^ Fintype.card K + B') ∧ 0 ≤ Nat.card (Word (Letter h s)) * ε := by and_intros <;> positivity
  unfold loss at l; and_intros <;> linarith

theorem large : B' ≤ π.bound B' ∧ (1 + (h * s + 2 * π.d : ℝ)) ^ π.d + 1 ≤ π.bound B' ∧ 2 ^ h ≤ π.bound B' := by
  have : 0 ≤ (1 + (h * s + 2 * π.d : ℝ)) ^ π.d ∧ (0 : ℝ) ≤ 2 ^ h := by constructor <;> positivity
  unfold LetterRoles.bound; and_intros <;> linarith [r.numbers.2.1]

def sampleFactorBundle : SecondFactorBundle π (π.bound B') δ 𝔽.toClass :=
  have m := w.N_mem List.mem_cons_self
  ⟨w.priv, w.mark, σ.all, w.N, w.unit, w.Q, w.ρ, w.Φ, w.subset, w.unit_pos, w.N_top, (w.N_on · |>.rel), w.Q_on, w.on_ρ.1, w.packing.2.2, w.packing.1,
    w.N_mem (.tail _ List.mem_cons_self), ⟨r.le w.packing.2.1, (m.1 · |>.mono r.le), (r.le <| m.2 ·)⟩, w.N_acts, r.standard.coins ▸ w.X.mod_dep _,
    by simp [r.standard.coins, Cube.coins], fun t => (w.N_le t).trans (mul_le_mul_of_nonneg_right r.large.1 w.unit_pos.le),
    fun a b c => (w.vanishes.cut _ (r.standard.coins ▸ a) b c).trans ((mul_assoc ..).trans_le (mul_le_mul_of_nonneg_right r.small.1 w.unit_pos.le))⟩

theorem cube_le (b) {S c : Finset K} (l : #S ≤ h * s + 2 * π.d) : (w.cube b).rank S c ≤ (1 + (h * s + 2 * π.d)) ^ π.d * (Y b).unit := by
  have := r.rank_le b S
  rw [Cube.diagram_rank (w.obj_eq b), mul_div_left_comm] at this
  grw [Cube.rank_le, (div_le_iff₀ (Y b).unit_pos).1 (le_of_mul_le_mul_left this (pow_pos σ.pos _)), l]; exacts [by simp, (Y b).unit_pos.le]

theorem kernels (b) : Kernels (w.cube b).rank (δ * (Y b).unit) ∧ (w.cube b).Vanishes π.d (δ * (Y b).unit) :=
  have ⟨x, y⟩ := (Cube.regular_iff (w.obj_eq b)).1 (σ.regular b); have u := (Y b).unit_pos.le
  ⟨fun _ _ _ a b => (Cube.kernels _ x (mul_nonneg r.numbers.1 u) a b).trans (by grw [← mul_assoc, r.small.2.2.1]), fun _ _ a b => (y a b).trans (by grw [r.small.1])⟩

theorem tame (b) {z : Cube.Face K _} (e : z.e = σ.pick) (l : #z.s ≤ 2 * π.d) : r.sampleFactorBundle.Tame (w.us b z) (w.split b z) := by
  have u := (w.cube b).unit_pos z; have c := r.standard.coins
  have le := mul_le_mul_of_nonneg_right r.small.1 (mul_pos (w.secondFactorConstant_pos b z) w.unit_pos).le
  refine ⟨⟨w.secondFactorConstant_pos b z, w.split_on b z, w.acts_split b e, fun t => ?_⟩, c ▸ Cube.mod_dep _ _,
    fun a n x y => (z.kernels (r.kernels b).1 u.le (fun _ _ => Cube.dim_cut _ z) (c ▸ a) n x y).trans_eq (mul_assoc ..),
    fun a n x => ((r.kernels b).2.cut z (c ▸ a) n x).trans_eq (mul_assoc ..), fun {j t} m n => ?_, fun {j t} m n => ?_⟩
  · grw [Cube.dim_mod, r.cube_le b (S := z.corner t) ((card_union_le ..).trans (add_le_add ((card_map _).trans_le ((card_le_univ _).trans (by simp))) l)), mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [r.large.2.1]) (w.secondFactorConstant_pos b z).le
  all_goals obtain ⟨j, -, rfl⟩ := mem_map.1 (c ▸ m : j ∈ Cube.coins _ _)
  exacts [(w.splits b e n).1.trans le, (w.splits b e n).2.trans le]

theorem module (b) {D} (e : D = σ.flat b ∨ D = σ.wild b) : letI u := n * (D.unit * μ ^ (h * s)); r.sampleFactorBundle.Fits u (σ.mod D) ∧ r.sampleFactorBundle.Solves u (σ.mod D) := by
  have ⟨o, k⟩ : D.LiesOn (σ.sites ·.toLeft) ∧ D.rank = (σ.wild b).rank := by obtain rfl | rfl := e; exacts [⟨(σ.flat_spec b).1, σ.rank_eq b⟩, ⟨(σ.wild_spec b).1, rfl⟩]
  have ⟨e0, _, n1, _, d1, _⟩ := r.numbers; have μ0 := σ.pos; have := D.unit_pos; have := w.unit_pos
  refine ⟨⟨by positivity, σ.mod_on o, w.acts_mod o, fun t => ?_⟩, fun i x j y t n p q => ?_⟩
  · rw [w.dim_mod b o, ← mul_assoc _ n]; gcongr
    have one (R) : σ.p tᶜ.toRight R * ((Y b).restrict σ.x σ.pos R).rank (tᶜ.toLeft.map σ.pick) ≤ σ.p tᶜ.toRight R * ((1 + (h * s + 2 * π.d)) ^ π.d * μ ^ #tᶜ.toLeft) := by
      obtain e | e := eq_or_ne (σ.p tᶜ.toRight R) 0; · simp [e]
      have ⟨x, y⟩ := (σ.p_spec _).2.2 R e; have := (Y b).unit_pos
      refine mul_le_mul_of_nonneg_left ((Cube.restrict_rank (w.obj_eq b) (disjoint_left.2 (forall_mem_map.2 fun j _ => y j))).trans_le ?_) ((σ.p_spec _).1 R)
      rw [show (w.cube b).μ = μ from rfl, card_map]
      grw [r.cube_le b ((card_union_le ..).trans (add_le_add ((card_map _).trans_le ((card_le_univ _).trans (by simp))) (by omega)))]; field_simp; rfl
    have two := sub_le_iff_le_add.1 (le_of_abs_le (σ.rank_wild b tᶜ.toLeft tᶜ.toRight))
    grw [sum_le_sum fun R _ => one R, ← sum_mul, (σ.p_spec _).2.1, r.small.2.1.trans (d1.trans n1), toLeft_disjSum_toRight, toLeft_compl] at two
    grw [k, two, ← r.large.2.1]; field_simp; linarith
  rw [r.standard.coins] at x y; obtain ⟨i, -, rfl⟩ := mem_map.1 x; obtain ⟨j, -, rfl⟩ := mem_map.1 y
  refine (w.solves_mod b e0 e (mem_insert.not.2 (not_or_intro n p)) q).trans (mul_le_mul r.small.2.2.2.1 ?_ (by positivity) (e0.trans r.small.1))
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) n1) w.unit_pos.le

theorem coker (b T m) {R : Obj Ω} (c : R.In 𝔽.toClass) (o : R.In (On w.privᶜ)) : letI W := words π.letters (π.j :: tail T) []
    letI f (V) := size (r.sampleFactorBundle.module V R) W - rank w.Q (r.sampleFactorBundle.module V R) (deg W m) W
    ∃ g : Finset K → ℝ, (∀ S o, f (w.split b (σ.face (R := S) o le_rfl)) / w.us b (σ.face o le_rfl) = g S) ∧
      f (σ.mod (σ.wild b)) / ((σ.wild b).unit * μ ^ (h * s)) ≤ ∑ S, σ.p T S * g S + δ * ∑ v : Word (Letter h s), (w.N v.1.toFinset * R).dim := by
  set W := words π.letters (π.j :: tail T) []; let M := w.N * .const R
  have off (t) : (M t).In (On σ.allᶜ) := (w.N_off t).mul (o.on (Set.compl_subset_compl.2 w.subset))
  have far (t) : (M t).In (Apart w.Φ) := (r.sampleFactorBundle.apart.1 t).mul (o.mono fun _ _ _ o => (On.indep_compl (On.mono w.packing.2.2 Set.sdiff_subset) o).symm)
  have acts : Acts w.Q M := w.N_acts.mul (V := .const R)
    ⟨⟨Mod.top_anti _, fun _ => image_le (On.indep_compl (w.Q_on _) o.top)⟩, Mod.rel_anti _, fun _ => image_le (On.indep_compl (w.Q_on _) o.rel)⟩
  have pres (F) := w.isPres (F := F) (G := W) (f := (·.toLeftᶜ)) (U := σ.sites) off far acts r.le (r.sampleFactorBundle.mem.2.1 · |>.mul c)
    (fun _ _ l => compl_anti (toLeft_subset_toLeft l)) fun _ => rfl
  have dim {V : Mod Ω _} (o : ∀ t, (V t).In (On σ.all)) (a : Acts w.Q V) :=
    dim_packed (q := w.Q) (s := deg W m) (t := W) (U := V * M) w.packing.1 (fun t => (w.apart (o t)).mul (far t)) r.sampleFactorBundle.apart.2 (a.mul acts)
  have : Nonempty (Word (Letter h s)) := ⟨[], .nil⟩
  have pos : (0 : ℝ) < Nat.card (Word (Letter h s)) := Nat.cast_pos.2 Nat.card_pos; have μ0 := σ.pos; have e0 := r.numbers.1
  have z : src (σ.sections * M : Mod ..) ∅ = ⊥ := le_bot_iff.1 fun x m => funext fun w => by simpa using mem_total'.1 m w
  have key := σ.coker b T (pres (deg W m)) (Z := fun v => pack w.Φ (src (σ.sections * M : Mod ..) ({v.1} ∩ W) ⊓ nullSubspace (σ.sections * M : Mod ..) .univ)) fun v => by
    have x := ((pres ∅).mem v).2; have y := ((pres ∅).off v).2
    simp only [packed, wordRelations, Set.inter_empty, z, Lin.Map.image_bot, Lin.Sub.map_bot, sup_bot_eq] at x y
    exact ⟨x, y, le_inf (pack_mono inf_le_left) (pack_mono le_sup_left)⟩
  replace key := key.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun v => 2 * μ ^ (h * s) * (w.N v.1.toFinset * R).dim) fun v _ =>
    (mul_le_mul_of_nonneg_left (excess_packed w.packing.1 (w.coeff_apart far) r.sampleFactorBundle.apart.2 (w.acts.mul acts) v) (by positivity)).trans_eq (by
      rw [Mod.mul_apply, Obj.dim_mul ((σ.sections_off _).on Set.sdiff_subset) (off _), w.dim_sections b,
        show h * s = #v.1.toFinset.toLeftᶜ + #v.1.toFinset.toLeft by simp]; simp only [M, Mod.mul_apply, Mod.const_obj]; ring)) (by positivity)))
  refine ⟨fun S => (eval (fun v : Word _ => packed w.Φ w.Q (deg W m) W (σ.sections * M) {v.1}) fun v =>
    (((Y b).restrict σ.x σ.pos S).obj (v.1.toFinset.toLeftᶜ.map σ.pick)).pair).dim / ((Y b).unit * μ ^ #S) * (Nat.card (Word (Letter h s)) / μ ^ (h * s)), fun S o => ?_, ?_⟩
  · have x := dim (w.split_on b (σ.face o le_rfl)) (w.acts_split b rfl)
    rw [w.packed_eq (W := W) (F := deg W m) off far (w.split_on b _) (w.split_eq b o le_rfl · |>.2) (fun _ _ => (w.split_eq b o le_rfl _).1) (fun _ => And.left) .rfl, eq_div_iff pos.ne'] at x
    simp only [← Cube.restrict_obj (w.obj_eq b)] at x
    refine (congrArg (· / _) x.symm).trans ?_
    simp [us, Cube.unit, Sample.face, cube]; ring
  have x := dim (σ.mod_on (σ.wild_spec b).1) (w.acts_mod (σ.wild_spec b).1)
  rw [w.packed_eq (W := W) (F := deg W m) (D := fun t => (σ.wild b).obj (t.toLeftᶜ.disjSum T)) off far (σ.mod_on (σ.wild_spec b).1)
    (fun t => .on ⟨((σ.wild_spec b).1 _).1, ((σ.wild_spec b).1 _).2⟩ (by simp)) (fun v m => by rw [← r.standard.compl m]; rfl) (fun _ => And.left) .rfl, eq_div_iff pos.ne'] at x
  refine (congrArg (· / _) x.symm).trans_le ?_
  have := sum_nonneg (s := univ) fun (v : Word (Letter h s)) _ => (w.N v.1.toFinset * R).dim_nonneg
  grw [mul_div_mul_comm, key, add_mul, sum_mul, ← r.small.2.2.2.2]
  exact add_le_add (by simp only [mul_assoc, le_rfl]) (le_of_eq (by rw [← mul_sum]; field_simp; ring))

end Ready
end Twin

abbrev Sample.Cut (σ : Sample h s π.d Y rest zone k 𝔽 𝕟 μ B ε η n) := {z : Fin (π.d + 1) × Finset K × Finset K × Finset K //
  z.2.2.2 ⊆ z.2.2.1 ∧ Disjoint z.2.1 z.2.2.1 ∧ (∀ j, σ.pick j ∉ z.2.1 ∪ z.2.2.1) ∧ #z.2.2.1 ≤ 2 * π.d}

namespace Sample.Cut

def face (z : σ.Cut) : Cube.Face K (Fin h × Fin s) := ⟨σ.pick, _, _, _, z.2.1, z.2.2.1, z.2.2.2.1⟩
def weight (b : Fin (π.d + 1)) (T : Finset (Fin h)) (z : σ.Cut) : ℝ := if z.1 = (b, ∅, z.1.2.2.1, z.1.2.2.1) then σ.p T z.1.2.2.1 / n else 0

theorem sum_weight (b T) {f : σ.Cut → ℝ} (g : Finset K → ℝ) (e : ∀ R o, f ⟨(b, ∅, R, R), o⟩ = g R) : ∑ z, weight b T z * f z = (∑ R, σ.p T R * g R) / n := by
  rw [sum_div]; symm
  refine sum_bij_ne_zero (fun R _ n => ⟨(b, ∅, R, R), ?_⟩) ?_ ?_ (fun ⟨z, o⟩ _ n => ?_) fun R _ _ => ?_
  · have ⟨x, y⟩ := (σ.p_spec T).2.2 R fun e => n (by simp [e])
    exact ⟨le_rfl, by simp, by simpa only [empty_union], x.trans (by omega)⟩
  · simp
  · simp
  swap; · simp [weight, e, div_mul_eq_mul_div]
  obtain ⟨R, rfl⟩ : ∃ R, z = (b, ∅, R, R) := ⟨_, (ite_ne_right_iff.1 (left_ne_zero_of_mul n)).1⟩
  exact ⟨R, mem_univ _, by simpa only [weight, ite_true, e, div_mul_eq_mul_div] using n, rfl⟩

end Sample.Cut

open Sample.Cut in
set_option maxHeartbeats 800000 in
variable {w a limit ul} in
def Twin.Ready.stage (r : w.Ready δ a limit ul) : Stage π tail (π.bound B') δ 𝔽.toClass :=
  have n1 := r.numbers.2.2.1; have n0 := one_pos.trans_le n1; have μ0 := σ.pos; have δ0 := r.numbers.1.trans r.small.1
  { K := r.sampleFactorBundle, flat b := σ.mod (σ.flat (a b)), wild b := σ.mod (σ.wild (a b))
    uf b := n * ((σ.flat (a b)).unit * μ ^ (h * s)), uw b := n * ((σ.wild (a b)).unit * μ ^ (h * s))
    flat_spec b := r.module _ (.inl rfl)
    wild_spec b := (r.module _ (.inr rfl)).imp_right (⟨·, fun _ => ((σ.wild_spec _).2 _).mul (σ.sections_in fun _ _ => r.le (σ.x_spec _).1)⟩)
    dim_eq b t := by
      rw [w.dim_mod (a b) (σ.flat_spec _).1, w.dim_mod (a b) (σ.wild_spec _).1, σ.rank_eq]
      simp only [mul_div_mul_right _ _ (mul_pos (Diagram.unit_pos _) (pow_pos μ0 _)).ne']
    defect b f l m x y z := (w.defect _ (r.standard.rainbow x).choose_spec y z m).trans <|
      have p := (mul_pos (σ.flat (a b)).unit_pos (pow_pos μ0 (h * s))).le; mul_le_mul r.numbers.2.2.2.1 (le_mul_of_one_le_left p n1) p δ0
    Z := σ.Cut, split z := w.split (a z.1.1) z.face, us z := w.us (a z.1.1) z.face, twist z := z.1.1 + (#z.face.s - #z.face.c), order z := #z.face.c
    tame z := r.tame _ rfl z.2.2.2.2
    order_le z := (card_le_card z.2.1).trans z.2.2.2.2
    exact := by
      rintro ⟨⟨b, f, S, c⟩, l, d, off, few⟩ o (e : #c = _)
      dsimp only at l d off few
      obtain ⟨j, c, m, rfl, rfl⟩ := card_eq_succ.1 e
      obtain ⟨S, n, rfl⟩ : ∃ T, j ∉ T ∧ insert j T = S := ⟨_, notMem_erase j S, insert_erase (l (mem_insert_self ..))⟩
      have l' : c ⊆ S := (insert_subset_insert_iff m).1 l
      let x : σ.Cut := ⟨(b, insert j f, S, c), l', disjoint_insert_left.2 ⟨n, (disjoint_insert_right.1 d).2⟩, by simpa only [insert_union, union_insert] using off,
        (card_le_card (subset_insert ..)).trans few⟩
      let y : σ.Cut := ⟨(b, f, insert j S, c), (subset_insert ..).trans l, d, off, few⟩
      have u : (w.cube (a b)).unit x.face = (w.cube (a b)).unit y.face := by simp [Cube.unit, face, x, y, n, (disjoint_insert_right.1 d).1]; ring
      have corner (t : Finset (Letter h s)) : y.face.corner t = insert j (x.face.corner t) := union_insert ..
      have far : j ∉ x.face.corner (∅ : Finset (Letter h s)) := disjoint_left.1 (x.face.apart _) (mem_union_right _ (mem_insert_self ..))
      refine ⟨x, y, ⟨rfl, rfl, by simp [x, face, m, n], by have := card_le_card l'; simp [y, face, m, n]; omega⟩, congrArg (_ * ·) u, rfl, fun t => ?_, ?_⟩
      · have top : (w.split (a b) x.face t).top = (w.split (a b) y.face t).top ⊓ σ.x j := by simp [Cube.mod, Cube.obj, face, x, y, Twin.cube]; ac_rfl
        refine ⟨top.trans_le inf_le_left, inf_le_inf (top.trans_le inf_le_left) (sup_le_sup_right (Cube.mono _ (corner t ▸ subset_insert ..)) _), rfl, ?_⟩
        rw [top]; refine .trans ?_ ((w.cube (a b)).obj_rel (y.face.apart t) (y.2.1.trans subset_union_right) (Cube.indep_x _ j) fun i m =>
          Cube.off_x _ fun e => disjoint_left.1 (y.face.apart t) m (corner t ▸ e ▸ mem_insert_self ..))
        rw [sup_assoc, sup_comm (Finset.sup ..)]; exact congr(_ ⊓ (_ ⊔ $(sup_insert (f := σ.x) (b := j) (s := c))))
      rw [Cube.dim_mod, Cube.dim_mod, Cube.dim_mod, u]
      have := mul_le_mul_of_nonneg_right ((r.kernels (a b)).1 (l'.trans subset_union_right) far) ((w.cube (a b)).unit_pos y.face).le
      rwa [kernel, ← union_insert, sub_mul, add_mul, mul_assoc] at this
    empty o x y := by
      obtain ⟨R, l, rfl⟩ := exists_subset_card_eq (s := (univ.map σ.pick)ᶜ) (n := o) (by have := r.many; simp [card_compl]; omega)
      refine ⟨⟨(0, ∅, R, R), le_rfl, by simp, fun j m => mem_compl.1 (l (by simpa using m)) (mem_map_of_mem _ (mem_univ j)), y⟩, rfl, by simp [face], ?_⟩
      rw [Cube.dim_mod, Twin.us, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ((r.kernels _).2 subset_union_right x) (Cube.unit_pos ..).le
    p := weight
    P o := ∑ T, (-1) ^ (h - #T) * ((∑ R with #R = o, σ.p T R) / n)
    p_spec b T := ⟨fun z => by unfold weight; split; exacts [div_nonneg ((σ.p_spec T).1 _) n0.le, le_rfl], by
      simpa only [mul_one] using (sum_weight (σ := σ) b T (f := fun _ => 1) (fun _ => 1) fun _ _ => rfl).trans_le (by simpa [div_le_one n0] using (σ.p_spec T).2.1)⟩
    P_spec := ⟨by simpa [filter_eq', ← mul_div_assoc, ← sum_div, σ.sum_p], fun o => (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 1 fun T _ => by
      have ⟨p, l, _⟩ := σ.p_spec T
      rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (div_nonneg (sum_nonneg fun R _ => p R) n0.le), div_le_one n0]
      exact (sum_le_univ_sum_of_nonneg p).trans l).trans (by simpa using r.large.2.2))⟩
    sum_eq b f := by
      simp only [sum_mul]; rw [sum_comm]; refine sum_congr rfl fun T _ => ?_
      rw [sum_weight b T (f #· b) (by simp [face]), length_tail]; simp only [mul_assoc, ← mul_sum, div_mul_eq_mul_div, ← sum_div]; congr 2
      simp only [sum_filter, sum_mul]; rw [sum_comm]; refine sum_congr rfl fun R _ => ?_
      obtain e | e := eq_or_ne (σ.p T R) 0; exacts [by simp [e], by simp [((σ.p_spec T).2.2 R e).1]]
    dim_wild b T v m := by
      set t := v.toFinset; have := (σ.wild (a b)).unit_pos
      rw [sum_weight b T (fun R => ((Y (a b)).restrict σ.x μ0 R).rank (t.toLeftᶜ.map σ.pick) / μ ^ #t.toLeftᶜ) fun R o => by
        rw [Cube.dim_mod, Twin.us, mul_div_mul_right _ _ (Cube.unit_pos ..).ne', eq_div_iff (by positivity)]
        refine .trans ?_ (Cube.restrict_rank (w.obj_eq _) (disjoint_left.2 (forall_mem_map.2 fun j _ => by simpa using o.2.2.1 j))).symm
        rw [card_map, div_mul_eq_mul_div, mul_div_assoc]; rfl, w.dim_mod (a b) (σ.wild_spec _).1, mul_div_mul_right _ _ (by positivity), r.standard.compl m]
      simp only [← mul_div_assoc, ← sum_div, ← sub_div, abs_div, abs_of_pos n0, abs_of_pos (pow_pos μ0 _)]
      grw [σ.rank_wild, mul_div_cancel_right₀ _ (by positivity), r.small.2.1, div_le_self δ0 n1]
    coker_wild b T m R c o := by
      obtain ⟨g, e, l⟩ := r.coker (a b) T m c o
      rw [sum_weight b T g fun S o => e S (by simpa using o.2.2.1), mul_comm n, ← div_div]
      exact (div_le_div_of_nonneg_right l n0.le).trans ((add_div ..).trans_le (add_le_add le_rfl (div_le_self (mul_nonneg δ0 (sum_nonneg (by simp))) n1)))
    limit := limit, ul m := ul m / w.unit
    limit_spec := have ⟨a, b, c, d, e⟩ := r.limit_spec
      ⟨div_pos a w.unit_pos, b, c, d, e.trans ((mul_le_mul_of_nonneg_right r.large.1 a.le).trans_eq (congrArg _ (div_mul_cancel₀ _ w.unit_pos.ne').symm))⟩
    merge z R X e x y o l := by
      replace e := card_eq_zero.1 e
      obtain ⟨V, top, -, rel, oV, i, ρ, -, u⟩ := w.exists_factor (a z.1.1) (z := z.face) rfl {π.j}
      have key := r.merge z.1.1 (z.face.corner {π.j}) (z.1.1 + (#z.face.s - #z.face.c)) R X (by
        obtain ⟨j, -, k⟩ := mem_map.1 (r.standard.coins ▸ π.j_mem : _ ∈ Cube.coins _ _)
        have := card_compl_add_card {j}
        rw [Cube.Face.corner, card_union_of_disjoint (disjoint_left.2 (forall_mem_map.2 fun j _ => mt (mem_union_right _) (z.face.off j))), card_map,
          show toLeft {π.j} = {j} by ext; simp [← k], e]
        simp only [card_singleton, Fintype.card_prod, Fintype.card_fin, card_empty] at this ⊢; omega) x y o l
      generalize (Y (a z.1.1)).obj _ * _ = Z at top rel i key
      have p := mul_pos (w.secondFactorConstant_pos (a z.1.1) z.face) w.unit_pos
      generalize (Y (a z.1.1)).unit * _ * _ = c at u key
      have j : (Z.mod w.ρ).In (Apart V) := ⟨i.top, Indep.sup_left i.rel (.inf_left i.top ρ)⟩
      have k : R.In (Apart V) := ⟨(On.indep_compl (On.inl oV) x).symm, (On.indep_compl oV y).symm⟩
      have : ((w.split (a z.1.1) z.face * w.N).mod w.ρ {π.j} * R).dim = (Z.mod w.ρ * R).dim * rk V := by
        refine .trans (congrArg₂ exc ?_ ?_) (isProduct_inf.excess_tensor_eq (j.mul k).top (j.mul k).rel)
        · exact (congrArg (· ⊓ _) top).trans (inf_right_comm ..)
        rw [Obj.mul_rel, Obj.mul_rel, Indep.sup_inf (.inf_left j.rel k.top) (.inf_left j.top k.rel), Mod.mod_rel, Mod.mod_top, top, rel e, inf_right_comm _ V w.ρ,
          ← Indep.sup_inf i.rel (.inf_left i.top ρ), inf_right_comm _ V, inf_right_comm _ V]; rfl
      have u0 := w.unit_pos; have := exc_nonneg R.top X
      grw [r.small.1] at key
      refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right key u0.le).trans_eq (mul_right_comm ..))
      rw [← abs_of_pos u0, ← abs_mul, abs_of_pos u0, sub_mul, div_div_eq_mul_div, mul_div_right_comm]; congr 2
      refine (congrArg (· / _) ‹_ = _ * rk V›).trans ?_
      rw [← mul_div_mul_right _ c (right_ne_zero_of_mul (u ▸ p.ne')), u, ← div_div, div_mul_cancel₀ _ u0.ne'] }

end SteinbergForms.ModuleWords
