import Gln.GaussianModel.SteinbergForms.Descent.Kernels.KernelSequences
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.KunnethProduct

noncomputable section
namespace SteinbergForms.Descent.Kernel
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Function Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {I Λ Λ' : Type} [DecidableEq I] [DecidableEq Λ] [DecidableEq Λ']

@[simp] theorem h_map (K : Kernel Ω I Λ) (e : Emb Ω Ω') : (K.map e.toHom).h = K.h := by
  ext n j; rw [h, h, Cx.h, Cx.h, ← e.excess_hom_eq]; simp [Cx.cycles, Cx.bounds, within]

theorem h_of_zero {K : Kernel Ω I Λ} {m} (d : K.d = 0) (e : ∀ i, K.deg i = m) (n j) : K.h n j = if n = m then rk (K.twist j).sub else 0 := by
  have b (n) : ((K.spaces Unit).twist j).bounds n () = ⊥ := le_bot_iff.1 (map_le_iff.2 fun _ _ => by simp [d])
  rw [h, Cx.h_eq_sub, b, b, rk_bot, sub_zero, sub_zero]; split_ifs with c
  · congr 1; ext; simp [c, e]
  · exact rk_eq_zero.2 (le_bot_iff.1 fun _ h => mem_bot.2 (funext fun i => mem_within.1 h.2 i (by grind)))

theorem rk_within {κ : Type} [Finite κ] (p : κ → Prop) : rk (within p : Ω.Sub κ) = Set.ncard {i | p i} := by
  classical
  rw [← rk_map_eq (f := .pull (Subtype.val : {i | p i} → κ)) (by simp [funext_iff]; grind), ← Nat.card_coe_set_eq, ← rk_top (L := Ω)]
  exact congrArg rk (top_le_iff.1 fun x _ => Lin.Sub.mem_map.2 ⟨fun i => if h : p i then x ⟨i, h⟩ else 0, by simp +contextual, by simp +contextual [funext_iff]⟩)

def subst {R : Type} [AddCommGroup R] (f : Λ → Option Λ') : (Λ' → R) →+ Λ → R :=
  .mk' (fun u l => (f l).elim 0 u) fun _ _ => by ext l; simp only [Pi.add_apply]; cases f l <;> simp

@[simp] theorem subst_apply {R : Type} [AddCommGroup R] (f : Λ → Option Λ') (u : Λ' → R) (l) : subst f u l = (f l).elim 0 u := rfl

theorem subst_mono (f : Λ → Option Λ') : Monotone (subst (R := ℤ) f) := fun _ _ h l => by simp only [subst_apply]; cases f l <;> simp [h _]

theorem exact_subst {K : Kernel Ω I Λ} {f : Λ → Option Λ'} (i : ∀ a b c, f a = some c → f b = some c → a = b) {c j} (h : ∀ l, K.Exact (c + subst f j) l) (l) :
    (K.comap (subst f) (subst_mono f) c).Exact j l := by
  by_cases m : ∃ k, f k = some l
  · obtain ⟨k, m⟩ := m
    have e : subst f (Pi.single l (1 : ℤ)) = Pi.single k 1 := by ext a; simp only [subst_apply]; cases e : f a <;> simp <;> grind
    constructor <;> simp only [map_add, e, ← add_assoc]; exacts [@(h k).sup, @(h k).inf]
  · have e : subst f (Pi.single l (1 : ℤ)) = 0 := by ext a; simp only [subst_apply]; cases e : f a <;> simp; grind
    constructor <;> simp [e]

theorem subst_update {f : Λ → Option Λ'} (i : ∀ a b c, f a = some c → f b = some c → a = b) (c : Λ → ℝ) (u : Λ' → ℝ) (l) :
    (∀ s, subst f (update u l s) = subst f u) ∨ ∃ k, f k = some l ∧ ∀ s, c + subst f (update u l s) = update (c + subst f u) k (c k + s) := by
  by_cases m : ∃ k, f k = some l
  · exact .inr (m.imp fun k m => ⟨m, fun s => by ext a; simp only [subst_apply, update_apply, Pi.add_apply]; cases e : f a <;> simp <;> grind⟩)
  · exact .inl fun s => by ext a; simp only [subst_apply]; cases e : f a <;> simp; grind

@[simps] def _root_.SteinbergForms.Descent.Table.subst (T : Table Λ) (f : Λ → Option Λ') (i : ∀ a b c, f a = some c → f b = some c → a = b) (c : Λ → ℝ) : Table Λ' where
  p u := T.p (c + Kernel.subst f u)
  deg u := T.deg (c + Kernel.subst f u)
  sign _ := T.sign _
  affine u l s := by
    obtain e | ⟨k, -, e⟩ := subst_update i c u l
    · simp [e]
    · obtain ⟨_, _, h⟩ := Seq.line T.affine (c + Kernel.subst f u) k; simp only [e, h, smul_eq_mul]; ring
  same {u l s} := by obtain e | ⟨k, -, e⟩ := subst_update i c u l <;> rw [e]; exacts [fun _ => rfl, T.same]
  falls {u l s} o := by obtain e | ⟨k, m, e⟩ := subst_update i c u l <;> rw [e]; exacts [fun h => absurd (mul_self_nonneg _) h.not_ge, T.falls (by simpa [m])]

namespace Seq
variable {K K' : ℕ → Kernel Ω Empty Λ} {p q : (Λ → ℝ) → ℝ} {deg : (Λ → ℝ) → ℤ} {j : ℕ → Λ → ℤ} {n n' : ℤ} {r r' : ℝ} {f : Λ → Option Λ'}

theorem hasSum_size (E : Cx Ω Unit) : HasSum (E.h · ()) (E.size ()) := by simpa [Cx.size] using hasSum_h E 1

theorem Sharp.of_le {f g : ℕ → ℝ} (a : Tendsto f atTop (𝓝 r)) (b : Tendsto g atTop (𝓝 r)) (c : ∀ v, f v ≤ (cx (K v) (j v)).h n ())
    (d : ∀ v, (cx (K v) (j v)).size () ≤ g v) : Sharp K j n r :=
  ⟨a.squeeze b c fun v => Cx.h_le_size.trans (d v), a.squeeze b (fun v => (c v).trans Cx.h_le_size) d⟩

theorem Sharp.congr (h : Sharp K j n r) (e : ∀ v, (K' v).h = (K v).h) : Sharp K' j n r :=
  .of_le h.1 h.2 (fun v => (congrFun₂ (e v) ..).ge) fun v => (finsum_congr fun _ => congrFun₂ (e v) ..).le

theorem Sharp.mul (h : Sharp K j n r) (h' : Sharp K' j n' r') (i : ∀ v, Indep (K v).sub (K' v).sub) : Sharp (fun v => (K v).mul (K' v)) j (n + n') (r * r') := by
  refine .of_le (h.1.mul h'.1) (h.2.mul h'.2) (fun v => ?_) fun v => hasSum_le_of_sum_le (hasSum_size _) fun s => ?_
  · simpa [Kernel.h] using le_hasSum (hasSum_h_mul (i v) (n + n') (j v)) n' fun _ _ => mul_nonneg (Cx.h_nonneg ..) (Cx.h_nonneg ..)
  refine hasSum_le (fun a => ?_) (hasSum_sum fun m _ => hasSum_h_mul (i v) m (j v)) ((hasSum_size (cx (K' v) (j v))).mul_left _)
  rw [← Finset.sum_mul]
  have : HasSum (fun m => (K v).h (m - a) (j v)) _ := ((Equiv.subRight a).hasSum_iff.2 (hasSum_size (cx (K v) (j v))) :)
  exact mul_le_mul_of_nonneg_right (sum_le_hasSum s (fun _ _ => Cx.h_nonneg ..) this) (Cx.h_nonneg ..)

theorem KernelSequenceCondition.subst {j : ℕ → Λ' → ℤ} {u} (h : KernelSequenceCondition j u) (f : Λ → Option Λ') (c : Λ → ℝ) : KernelSequenceCondition (fun v => fl c v + Kernel.subst f (j v)) (c + Kernel.subst f u) := fun l =>
  (kernelSequenceCondition_fl c l).add (by simp only [subst_apply]; cases f l; exacts [by simp [SequenceTendsTo], h _])

theorem Tends.subst (t : Tends K p deg) (f : Λ → Option Λ') (i : ∀ a b c, f a = some c → f b = some c → a = b) (c : Λ → ℝ) :
    Tends (fun v => (K v).comap _ (subst_mono f) (fl c v)) (fun u => p (c + Kernel.subst f u)) fun u => deg (c + Kernel.subst f u) :=
  ⟨(t.table.subst f i c).affine, fun _ => t.sign _, fun j j' u u' a b => (t.windows (a.subst f c) (b.subst f c)).mono fun v h _ x y =>
    exact_subst i (h _ (by grw [subst_mono f x]) (by grw [subst_mono f y])), fun a => ⟨(t.sharp (a.subst f c)).1, (t.sharp (a.subst f c)).2⟩⟩

theorem Natural.congr (h : Natural Ω p) (e : ∀ u, p u = q u) : Natural Ω q := funext e ▸ h

theorem Natural.affine : Natural Ω p → MultiAffine p | ⟨_, _, t⟩ => t.affine

theorem Natural.subst (h : Natural Ω p) (f : Λ → Option Λ') (c : Λ → ℝ) (i : ∀ a b c, f a = some c → f b = some c → a = b) :
    Natural Ω fun u => p fun l => c l + (f l).elim 0 u :=
  let ⟨_, _, t⟩ := h; ⟨_, _, t.subst f i c⟩

theorem Natural.mul {q : (Λ' → ℝ) → ℝ} : Natural Ω p → Natural Ω q → Natural Ω fun u : Λ ⊕ Λ' → ℝ => p (fun l => u (.inl l)) * q fun l => u (.inr l) := by
  rintro ⟨K, d, t⟩ ⟨K', d', t'⟩
  choose g i using fun v => exists_indep (K v).sub (K' v).sub
  replace t := t.subst (Λ' := Λ ⊕ Λ') (some <| .inl ·) (by grind) 0
  replace t' := t'.subst (Λ' := Λ ⊕ Λ') (some <| .inr ·) (by grind) 0
  let T := Table.mul (T := t.table) (T' := t'.table) (L := .range .inl) (by simp +contextual [Table.Only, Kernel.subst]) (by simp +contextual [Table.Only, Kernel.subst])
  refine .congr (p := T.p) ⟨fun v => ((K v).comap _ (subst_mono (some <| .inl ·)) (fl 0 v)).mul (((K' v).comap _ (subst_mono (some <| .inr ·)) (fl 0 v)).map (perm (g v)).toHom),
    T.deg, T.affine, T.sign, fun j j' u u' a b => ?_, fun {_ u} a => ?_⟩ (by simp [T, Kernel.subst])
  · filter_upwards [t.windows a b, t'.windows a b] with v x y k a b l
    refine (x k a b l).mul (L := .range .inl) ((y k a b l).map _) ?_ ?_ <;> constructor <;> simp +contextual [Kernel.subst, ← Pi.zero_def]
  · rw [show |T.p u| = _ from abs_mul (t.table.p u) (t'.table.p u)]; exact (t.sharp a).mul ((t'.sharp a).congr fun _ => h_map ..) i

variable [Complete Ω] [IsRich Ω]

theorem exists_scale (K : Kernel Ω Empty Λ) {c : ℝ} (z : 0 ≤ c) (m : ℤ) : ∃ K' : Kernel Ω Empty Λ, (∀ j l, K.Exact j l → K'.Exact j l) ∧
    ∀ j, (∀ n, (cx K' j).h n () = (cx K j).h (n - m) () * c) ∧ (cx K' j).size () = (cx K j).size () * c := by
  obtain ⟨R, cR, o⟩ := exists_on K.sub
  obtain ⟨G, -, o', g, -⟩ := exists_hall_matrix (L := Ω) (Fin ⌈c⌉₊) rich_top cR z (by simpa using Nat.le_ceil c) one_pos
  let C : Kernel Ω Empty Λ :=
    { κ := Fin ⌈c⌉₊, coins := ∅, deg _ := m, corner _ := ∅, d := 0, sub := G, move _ i := i, box _ _ := True, corner_subset := by simp, dd := by simp
      support r := (of_row_ne_zero r (fun _ => False) (by simp)).elim, d_mem := by simp, graded n S h := by by_cases e : m = n ∧ ∅ = S <;> simp [e, h]
      move_zero := by simp, move_add := by simp, deg_move := by simp, corner_move := by simp, d_move := by simp, move_mem := by simp, box_move := by simp
      d_box := by simp, box_mem _ _ _ h e _ := funext (e · trivial) ▸ h }
  refine ⟨K.mul C, fun j l h => ⟨fun b => by simpa [C] using h.sup b.1, fun a b => ⟨h.inf a.1 b.1, trivial⟩⟩, fun j => ?_⟩
  suffices ∀ n, (cx (K.mul C) j).h n () = (cx K j).h (n - m) () * c from
    ⟨this, by simp only [Cx.size, this, ← finsum_mul]; congr 1; exact finsum_comp_equiv (Equiv.subRight m) (f := ((cx K j).h · ()))⟩
  refine fun n => (h_mul (K' := C) (On.indep_compl o o') n j).trans ?_
  simp only [h_of_zero (K := C) (m := m) rfl fun _ => rfl]
  rw [finsum_eq_single _ m (by simp +contextual), ite_eq_left rfl, inf_eq_left.2 fun _ _ => mem_within.2 fun _ => absurd trivial]; exact congrArg _ g

theorem Windows.scale (w : Windows K) {c : ℝ} (z : 0 ≤ c) (m : ℤ) :
    ∃ K' : ℕ → Kernel Ω Empty Λ, Windows K' ∧ ∀ {j n r}, Sharp K j n r → Sharp K' j (n + m) (r * c) := by
  choose K' e h using fun v => exists_scale (K v) z m
  exact ⟨K', fun _ _ _ _ a b => (w a b).mono (by grind), fun s => .of_le (s.1.mul_const c) (s.2.mul_const c) (by simp [h]) (by simp [h])⟩

theorem Natural.smul : Natural Ω p → ∀ c : ℝ, Natural Ω fun u => p u * c := by
  rintro ⟨K, d, t⟩ c
  obtain ⟨m, s⟩ : ∃ m : ℤ, 0 ≤ (-1) ^ m * c := (le_total 0 c).elim (fun _ => ⟨0, by simpa⟩) fun _ => ⟨1, by simpa⟩
  obtain ⟨K', w, h⟩ := t.windows.scale (abs_nonneg c) m
  exact ⟨K', (d · + m), fun u l s => by simp only [t.affine u l s, smul_eq_mul]; ring,
    fun u => by rw [zpow_add₀ (by simp)]; linarith [mul_nonneg (t.sign u) s], w, fun a => abs_mul (α := ℝ) .. ▸ h (t.sharp a)⟩

variable (Ω) in
abbrev monomials (N : ℕ) : Kernel Ω Empty Unit where
  κ := ZMod (N + 1)
  coins := ∅
  deg _ := 0
  corner _ := ∅
  d := 0
  sub := ⊤
  move a i := i - a ()
  box j i := ∃ k, (0 ≤ k ∧ k < j ()) ∧ (k : ℤ) = i
  corner_subset := by simp
  dd := by simp
  support r := (of_row_ne_zero r (fun _ => False) (by simp)).elim
  d_mem := by simp
  graded := by simp
  move_zero := by simp
  move_add _ _ _ := by simp; ring
  deg_move := by simp
  corner_move := by simp
  d_move := by simp
  move_mem := by simp
  box_move {a _ _ _} h l := fun ⟨k, p, e⟩ => ⟨k + a (), by have := h (); have := l (); simp at *; omega, by simp [e]⟩
  d_box r := (of_row_ne_zero r (fun _ => False) (by simp)).elim
  box_mem := by simp

theorem complex_cone_empty_eq_hom_cone (K : Kernel Ω Empty Λ) (s j) : cx (K.cone s ∅) j = ((K.spaces Unit).hom s j).cone := by
  unfold cx Family.twist Cx.Hom.cone; congr 1; ext; simp [forall_and, sub_eq_iff_eq_add]; aesop

theorem size_cone {A E : Cx Ω Unit} (f : A.Hom E) (n) : f.cone.size () ≤ E.size () + A.size () - 2 * f.rank n () := by
  have := hasSum_le (fun m => ?_) (((hasSum_size f.cone).add (hasSum_ite_eq n (f.rank n ()))).add (hasSum_ite_eq (n - 1) (f.rank n ())))
    ((hasSum_size E).add (hasSum_size A.shift))
  · rw [Cx.size_shift] at this; linarith
  · have := f.rank_nonneg m (); have := f.rank_nonneg (m + 1) ()
    simp only [f.h_cone, Cx.h_shift]; grind

theorem exists_line (M : ℕ) : ∃ K : Kernel Ω Empty Unit, ∀ j : Unit → ℤ, |j ()| < M → K.Exact j () ∧ j () ≤ (cx K j).h (-1) () ∧ -j () ≤ (cx K j).h 0 () ∧
    (cx K j).size () ≤ |(j () : ℝ)| := by
  let L := monomials Ω (4 * M)
  have inj {a b : ℤ} (e : (a : ZMod (4 * M + 1)) = b) (p : 0 ≤ a ∧ a ≤ 4 * M ∧ 0 ≤ b ∧ b ≤ 4 * M) : a = b := by
    rwa [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt, Int.emod_eq_of_lt] at e <;> omega
  have ex (j : Unit → ℤ) (p : 0 < j () ∧ j () < 4 * M) : L.Exact j () := by
    refine ⟨fun ⟨k, q, e⟩ => ?_, fun ⟨k, q, e⟩ ⟨k', q', e'⟩ => ⟨k', ?_, e'⟩⟩ <;> simp at q
    · by_cases k < j (); exacts [.inl ⟨k, by omega, e⟩, .inr ⟨k - 1, by omega, by simp [L, e]⟩]
    · simp at q'; have := @inj k (k' + 1) (by simp [L, e, e']) (by omega); omega
  let K := L.comap (.id _) monotone_id fun _ => 2 * M
  let s : Form Ω Unit := ⟨Bool, fun _ => M, fun b _ => if b then M else 0, ⊤, by simp [Pi.le_def], by simp [Pi.le_def]⟩
  refine ⟨K.cone s ∅, fun j p => ?_⟩
  rw [abs_lt] at p
  have ex (j : Unit → ℤ) (p : 0 < 2 * M + j () ∧ 2 * M + j () < 4 * M) : K.Exact j () := by
    constructor <;> simp only [K, AddMonoidHom.id_apply, ← add_assoc]; exacts [@(ex _ p).sup, @(ex _ p).inf]
  have count (S : Finset ℤ) (p : ∀ k ∈ S, 0 ≤ k ∧ k ≤ 4 * M) : rk (within fun i : ZMod (4 * M + 1) => ∃ k ∈ S, k = i : Ω.Sub _) = S.card := by
    rw [rk_within, ← Set.ncard_coe_finset, ← Set.InjOn.ncard_image fun a x b y e => inj e (by grind)]; rfl
  have h (j : Unit → ℤ) (p : 0 ≤ 2 * M + j () ∧ j () < 2 * M) (n) : (cx K j).h n () = if n = 0 then 2 * (M : ℝ) + j () else 0 := by
    refine (h_of_zero (K := K) (m := 0) rfl (fun _ => rfl) n j).trans (if_congr .rfl ?_ rfl)
    convert count (.Ico 0 (2 * M + j ())) (by grind) using 1
    · congr 1; ext; simp [K, L]
    · rw [Int.card_Ico]; norm_cast; omega
  let f := (K.spaces Unit).hom s j
  have r : 4 * (M : ℝ) + 3 * j () - |(j () : ℝ)| ≤ 2 * f.rank 0 () := by
    have b : (cx K j).bounds 0 () = ⊥ := le_bot_iff.1 (map_le_iff.2 fun _ _ => by simp [K, L])
    rw [Cx.Hom.rank, b, excess_bot₂]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((count (.Ico 0 (M + j ()) ∪ .Ico (max M (M + j ())) (2 * M + j ())) (by grind)).ge.trans (rk_mono fun x m => ?_)) two_pos.le)
    · rw [Finset.card_union_of_disjoint (by rw [Finset.disjoint_left]; grind), Int.card_Ico, Int.card_Ico]; norm_cast; grind
    classical
    refine Lin.Sub.mem_map.2 ⟨fun q => if q.2 then if K.box (j - s.width) (q.1 + M) then 0 else x (q.1 + M) else if K.box (j - s.width) q.1 then x q.1 else 0, ?_, ?_⟩
    · rw [Family.cycles_tens]
      refine mem_tens.2 ⟨fun c => ⟨⟨⟨trivial, mem_within.2 fun i n => ?_⟩, mem_within.2 fun _ => absurd rfl⟩, by simp [K, L]⟩, fun _ => trivial⟩
      cases c
      · exact ite_eq_right n
      refine ite_eq_left_iff.2 fun n' => mem_within.1 m _ fun ⟨k, q, e⟩ => ?_
      obtain q | q := Finset.mem_union.1 q
      exacts [n' ⟨k, by simp [s] at q ⊢; omega, e⟩, n ⟨k - M, by simp [s] at q ⊢; omega, by simp [e]⟩]
    · ext i; simp [f, s, K, L, -exists_and_left]; split <;> simp
  have i (n) : Indep ((K.spaces Unit).sub (j - s.width) n ()) s.sub := Indep.top_right
  have a := h j (by omega); have b := h (j - s.width) (by simp [s]; omega)
  have x := f.rank_le_source 0 (); have y := f.rank_le_target 0 (); have z := size_cone f 0
  have x' := f.rank_le_source 1 (); have y' := f.rank_le_target (-1) ()
  rw [Family.size_tens i] at z
  refine ⟨(ex _ (by simp [s]; omega)).cone (ex _ (by omega)) _, ?_⟩
  rw [complex_cone_empty_eq_hom_cone, f.h_cone, f.h_cone]
  simp only [Family.h_tens i, a, b, (hasSum_size (cx K j)).unique ((hasSum_ite_eq ..).congr_fun a),
    (hasSum_size (cx K (j - s.width))).unique ((hasSum_ite_eq ..).congr_fun b), show rk s.sub = 2 by simp [s], show (j - s.width) () = j () - M from rfl] at x y z x' y' ⊢
  norm_num at x y z x' y' ⊢
  refine ⟨?_, ?_, z.trans ?_⟩ <;> linarith

theorem natural_line : Natural Ω fun u : Unit → ℝ => u () := by
  choose L a using fun v : ℕ => exists_line (Ω := Ω) (v * v)
  choose K e h using fun v : ℕ => exists_scale (L v) (inv_nonneg.2 v.cast_nonneg) 1
  have b {j u} (t : KernelSequenceCondition (Λ := Unit) j u) : ∀ᶠ v : ℕ in atTop, |j v ()| < (v * v : ℕ) := by
    obtain ⟨N, t⟩ := t.bounded.exists
    filter_upwards [t, eventually_gt_atTop N] with v ⟨x, y⟩ z
    have x := Int.floor_le_iff.1 (x ()); have y := Int.le_floor.1 (y ())
    simp only [Pi.neg_apply, Pi.natCast_apply] at x y
    norm_cast at x y; push_cast at x y ⊢; zify at z; rw [abs_lt]; constructor <;> nlinarith
  refine ⟨K, fun u => if 0 ≤ u () then 0 else 1, by simp [MultiAffine], fun u => by split <;> simp <;> linarith, fun j j' u u' x y => ?_, fun {j u} t => ?_⟩
  · filter_upwards [b x, b y] with v x y i p q l using e _ _ _ (a v i (by have := p (); have := q (); grind)).1
  have k : ∀ᶠ v : ℕ in atTop, (if 0 ≤ u () then 1 else -1) * ((j v () : ℝ) / v) ≤ (cx (K v) (j v)).h (if 0 ≤ u () then 0 else 1) () ∧
      (cx (K v) (j v)).size () ≤ |(j v () : ℝ) / v| := (b t).mono fun v x => by
    obtain ⟨-, x, y, z⟩ := a v _ x
    simp only [h, abs_div, Nat.abs_cast]
    refine ⟨?_, by linear_combination (v : ℝ)⁻¹ * z⟩
    split <;> norm_num; exacts [by linear_combination (v : ℝ)⁻¹ * x, by linear_combination (v : ℝ)⁻¹ * y]
  have lo := Tendsto.const_mul (if 0 ≤ u () then 1 else -1) (t ())
  rw [show (if 0 ≤ u () then 1 else -1) * u () = |u ()| by grind] at lo
  constructor <;> refine lo.squeeze' (Tendsto.abs (t ())) (k.mono fun v k => ?_) (k.mono fun v k => ?_)
  exacts [k.1, Cx.h_le_size.trans k.2, k.1.trans Cx.h_le_size, k.2]

theorem natural_const (c : ℝ) : Natural Ω fun _ : Λ → ℝ => c := ((natural_line.subst (fun _ => none) 1 (by simp)).smul c).congr (by simp)

theorem Natural.limit [Fintype Λ] {q : ℕ → (Λ → ℝ) → ℝ} (h : ∀ m, Natural Ω (q m)) (t : ∀ u, Tendsto (q · u) atTop (𝓝 (p u))) : Natural Ω p := by
  by_cases! z : ∀ u, 0 = p u
  · exact (natural_const 0).congr z
  obtain ⟨o, z⟩ := z
  have a : MultiAffine p := fun u l s => tendsto_nhds_unique (t _) (((t _).add (((t _).sub (t _)).const_smul s)).congr fun m => ((h m).affine u l s).symm)
  obtain ⟨D, x, y, k⟩ := a.exists_grid z.symm a z.symm
  obtain ⟨n, s⟩ : ∃ n : ℤ, 0 ≤ (-1) ^ n * p o := (le_total 0 (p o)).elim (fun _ => ⟨0, by simpa⟩) fun _ => ⟨1, by simpa⟩
  choose K d h using h
  choose K' w H using fun m => (h m).windows.scale zero_le_one (n - d m o)
  refine natural_of_limit w a x y fun u m => ?_
  obtain ⟨c, e⟩ := Table.exists_deg (U := fun m => (h m).table) a t z.symm (k u m).1
  simp only [Tends.table_deg] at e
  refine ⟨n + c, _, ?_, (t u).abs, e.mono fun m e => by convert H m ((h m).sharp (kernelSequenceCondition_fl u)) using 1 <;> simp [e]; ring⟩
  have := ge_of_tendsto (b := 0) (((t u).mul (t o)).const_mul ((-1) ^ c)) <| e.mono fun m e => by
    have := mul_nonneg ((h m).sign u) ((h m).sign o)
    rw [e, zpow_add₀ (by simp)] at this; rw [← sign_sign (d m o) (q m o)]; linarith
  rw [zpow_add₀ (by simp)]; exact nonneg_of_mul_nonneg_left (by linarith [mul_nonneg this s]) (mul_self_pos.2 z.symm)

end Seq
end SteinbergForms.Descent.Kernel
