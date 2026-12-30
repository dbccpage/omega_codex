import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.Pencil
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Module.NegativeTwist

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Lam Submodule Function Filter Topology
open SteinbergRankThree (Bop)
open scoped ENNReal Finset

variable {K : Lin} [Tensor K] [ValuedField K] {M Λ I : Type} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup Λ] [PartialOrder Λ] [LinearOrder I]
  [Fintype I]

namespace Cox.IsMod

variable {C : Cox K M Λ} {N : Mod K M Λ} (h : C.IsMod N) {v : I → Λ} {y : I → C.R} (d : ∀ i, C.Deg (v i) (y i)) {u w : Λ}
include h d

theorem quot_le {Z} {Y : I → ComplexSubmodule K M} (l : Z ≤ N.A w) (m : ∀ i, ∀ s ∈ Z, C.act (y i) s ∈ Y i) :
    quot Z (N.B w) ≤ C.coh N 1 v (fun i _ => y i) w 0 + ∑ i, quot (Y i) (N.B (w + v i)) := by
  grw [quot_le_add Z _ (⨅ i, (N.B (w + v i)).comap (C.act (y i))), add_comm, coh, ← le_multiCubeCohomologyDim_zero (h.top.cube d w) (h.bot.cube d w), ← quot_pi]
  exact add_le_add (by grw [l]; simp) (quot_le_of_injective (.pi (C.act <| y ·)) (fun s k i _ => m i s k) fun _ _ k => (mem_iInf _).2 (k · trivial))

theorem coh_cut_le {a} (e : C.Deg u a) (w k) : C.coh (C.cut N u a) 1 v (fun i _ => y i) (w + u) k ≤ C.coh N 1 v (fun i _ => y i) (w + u) k +
    C.coh N 1 v (fun i _ => y i) w (k + 1) + ∑ s, C.kerDim N u a (w + ∑ i ∈ s, v i) := by
  have eq (s : Finset I) := add_right_comm w (∑ i ∈ s, v i) u
  have st {A} (a : C.Acts A) := a.stable (x := fun i _ => y i) fun i _ => d i
  have hom := IsHom.mk (f := fun _ => C.act a) (st h.top w) (st h.bot w) (st h.top (w + u)) (st h.bot (w + u)) (fun p => eq _ ▸ h.top e p)
    (fun _ p => eq _ ▸ h.bot e p) (by simp [C.act_comm a])
  refine le_trans ?_ ((hom.exact 1 k).2.2.trans (add_le_add_right ((multiCubeCohomologyDim_le ..).trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans
    (by simp [kerDim, eq]))) _))
  rw [multiCubeCohomologyDim_hull hom.a' hom.coker]; simp only [coh, Cox.cut, ← eq, add_sub_cancel_right, le_rfl]

theorem coh_le_kerDim {e} (le : ∀ s, ∀ t ⊆ s, ∀ i ∉ s, (∀ j ∈ t, j < i) → C.kerDim (C.cuts N v y t) (v i) (y i) (w + ∑ i ∈ s, v i) ≤ e) {k : ℤ}
    (lt : k < Fintype.card I) : C.coh N 1 v (fun i _ => y i) w k ≤ Fintype.card I * (2 ^ Fintype.card I * e) := by
  refine (multiCubeCohomologyDim_one (h.top.cube d w) (h.bot.cube d w) k).ge.trans (cubeCohomDim_le_of_regular (h.top.cube d w) (h.bot.cube d w) (fun s t l i n o =>
    le_trans ?_ (le s t l i n o)) lt)
  have e {s} (l : t ⊆ s) : fullHull (cutBy (C.act <| y ·) (fun s => N.A (w + ∑ i ∈ s, v i)) (fun s => N.B (w + ∑ i ∈ s, v i)) t s) =
      (C.cuts N v y t).B (w + ∑ i ∈ s, v i) := by
    simp +contextual only [cutBy, cuts, fun j m => Finset.sum_erase_eq_sub (f := v) (@l j m), add_sub_assoc]
  rw [kerDim, add_assoc, add_comm _ (v i), ← Finset.sum_insert n, ← e l, ← e (by grind), quot_hull]
  exact quot_mono (inf_le_inf_left _ (Submodule.comap_mono (le_hull _))) le_rfl

omit d [Fintype I] in
theorem cuts (v) (y : I → C.R) (t) : C.IsMod (C.cuts N v y t) := by
  induction t using Finset.induction with
  | empty => rwa [h.cuts_empty]
  | insert i t n ih => rw [cuts_cons n]; exact ih.cut ..

end Cox.IsMod

def dir (i : Option I) : Option I → ℤ := Pi.single i 1

omit [Fintype I] in
theorem dir_nonneg (i : Option I) : 0 ≤ dir i := by simp [dir]

variable (K I) in
structure Deep (h : ℕ) where
  {M : Type}
  [group : AddCommGroup M]
  [module : Module (Bop K)ᵐᵒᵖ M]
  {C : Cox K M (Option I → ℤ)}
  {N : Mod K M (Option I → ℤ)}
  {q : Option I → Fin h → C.R}
  {x : I → C.R}
  U : ℝ≥0∞
  isMod : C.IsMod N
  deg (i c) : C.Deg (dir i) (q i c)
  deg_x (i) : C.Deg (dir (some i)) (x i)
  least (i t c j w) : (∀ k ∈ t, k < i) → letI Q := C.tors (C.cuts N (dir <| some ·) x t) (dir (some i)) (q i c) j
    C.kerDim Q (dir (some i)) (x i) w ≤ C.kerDim Q (dir (some i)) (q i c) w

attribute [instance] Deep.group Deep.module

theorem exists_deep {C : Cox K M (Option I → ℤ)} {N N'} (a : C.IsMod N) (b : C.IsMod N') {h} {q : I → Fin h → C.R}
    (d : ∀ i, ∀ f ∈ span C.k (.range (q i)), C.Deg (dir (some i)) f) : ∃ x : I → C.R, ∀ i, x i ∈ span C.k (.range (q i)) ∧ ∀ c w,
      C.kerDim N' (dir (some i)) (x i) w ≤ C.kerDim N' (dir (some i)) (q i c) w ∧ ∀ t j, (∀ k ∈ t, k < i) →
        letI Q := C.tors (C.cuts N (dir <| some ·) x t) (dir (some i)) (q i c) j; C.kerDim Q (dir (some i)) (x i) w ≤ C.kerDim Q (dir (some i)) (q i c) w := by
  choose y m k using fun (i : I) (x : I → C.R) => Cox.exists_least (d i) (T := Option (Finset I × Fin h × ℕ) × (Option I → ℤ))
    (N := fun p => p.1.elim N' fun p => C.tors (C.cuts N (dir <| some ·) x p.1) (dir (some i)) (q i p.2.1) p.2.2)
    (fun p => by cases p.1; exacts [b, (a.cuts ..).tors ..]) (·.2)
  obtain ⟨x, e⟩ : ∃ x : I → C.R, ∀ i, x i = y i fun k => if k < i then x k else 0 :=
    ⟨WellFoundedLT.fix fun i x => y i fun k => if l : k < i then x k l else 0, WellFoundedLT.fix_eq _⟩
  refine ⟨x, fun i => e i ▸ ⟨m i _, fun c w => ⟨k i _ c (none, w), fun t j l => ?_⟩⟩⟩
  simpa +contextual only [Option.elim, Cox.cuts, l, ite_true] using k i (fun k => if k < i then x k else 0) c (some (t, c, j), w)

namespace Deep

variable {h : ℕ} (D : Deep K I h)

abbrev cuts (t : Finset I) := D.C.cuts D.N (dir <| some ·) D.x t

def coh (t : Finset I) (i : Option I) (w : Option I → ℤ) (k : ℤ) : ℝ≥0∞ := D.C.coh (D.cuts t) 1 (fun _ => dir i) (fun c _ => D.q i c) w k

def ker (t : Finset I) (i : I) (w : Option I → ℤ) : ℝ≥0∞ := D.C.kerDim (D.cuts t) (dir (some i)) (D.x i) w

variable (𝓕 : Filter (Deep K I h)) {f g : Deep K I h → ℝ≥0∞}

def Tiny (f : Deep K I h → ℝ≥0∞) : Prop := Tendsto (fun D => f D / D.U) 𝓕 (𝓝 0)

variable {𝓕}

set_option linter.unusedSectionVars false

theorem Tiny.mono (a : Tiny 𝓕 f) (l : ∀ D, g D ≤ f D) : Tiny 𝓕 g := tendsto_nhds_bot_mono' a fun D => by grw [l]

theorem Tiny.add (a : Tiny 𝓕 f) (b : Tiny 𝓕 g) : Tiny 𝓕 fun D => f D + g D := by simpa [Tiny, ENNReal.add_div] using Tendsto.add a b

theorem Tiny.sum {ι : Type} (s : Finset ι) {f : ι → _} (a : ∀ i ∈ s, Tiny 𝓕 (f i)) : Tiny 𝓕 fun D => ∑ i ∈ s, f i D := by
  simpa [Tiny, div_eq_mul_inv, Finset.sum_mul] using tendsto_finsetSum s a

variable (𝓕) in
structure Depth (t : Finset I) (W : Set (Option I → ℤ)) (n : ℤ) : Prop where
  up {w} : w ∈ W → ∀ l : ℕ, w + l • dir none ∈ W
  le {w} : w ∈ W → ∑ i ∈ t, dir (some i) ≤ w
  plain {w} : w ∈ W → ∀ k < n, Tiny 𝓕 (·.coh t none w k)
  far {w} : ∑ i ∈ t, dir (some i) ≤ w → ∀ᶠ l : ℕ in atTop, w + l • dir none ∈ W ∧ ∀ i, ∀ k < n, Tiny 𝓕 (·.coh t (some i) (w + l • dir none) k)

variable {t : Finset I} {W : Set (Option I → ℤ)} {n : ℤ} (size : ∀ w ≥ 0, ∃ c ≠ ⊤, ∀ᶠ D in 𝓕, quot (D.N.A w) (D.N.B w) / D.U ≤ c)
include size

theorem Depth.ker (d : Depth 𝓕 t W n) (pos : 0 < n) {i} (max : ∀ j ∈ t, j < i) {w} (m : w ∈ W) : Tiny 𝓕 (·.ker t i w) := by
  let Z (D : Deep K I h) (e : Fin h → ℕ) (w) := D.N.A w ⊓ ⨅ c, (D.C.tors (D.cuts t) (dir (some i)) (D.q i c) (e c)).B w
  have mod (D : Deep K I h) : D.C.IsMod (D.cuts t) := D.isMod.cuts ..
  have far (e w) (l : ∑ i ∈ t, dir (some i) ≤ w) : ∀ᶠ l : ℕ in atTop, Tiny 𝓕 fun D => quot (Z D e (w + l • dir none)) ((D.cuts t).B (w + l • dir none)) := by
    induction e using WellFoundedLT.induction generalizing w with | _ e ih
    by_cases! z : ∃ c, e c = 0
    · obtain ⟨c, z⟩ := z
      refine .of_forall fun l => Tiny.mono (f := 0) (by simpa [Tiny] using tendsto_const_nhds) fun D => (quot_eq_zero fun s m => ?_).le
      simpa [Cox.tors, z, D.isMod.unit m.1] using (mem_iInf _).1 m.2 c
    filter_upwards [d.far l, eventually_all.2 fun c => ih (update e c (e c - 1)) (by simpa using Nat.pos_of_ne_zero (z c)) _
      (le_add_of_le_of_nonneg l (dir_nonneg i))] with l a b
    simp only [add_right_comm w (dir _)] at b
    refine ((a.2 i 0 pos).add (.sum _ fun c _ => b c)).mono fun D => (mod D).quot_le (D.deg i) inf_le_left fun c s m =>
      ⟨D.isMod.top (D.deg i c) m.1, (mem_iInf _).2 fun b => ?_⟩
    have k := (mem_iInf _).1 m.2 b
    obtain rfl | ne := eq_or_ne b c
    · obtain ⟨j, z⟩ := Nat.exists_eq_add_one_of_ne_zero (z b)
      simpa [-nsmul_eq_mul, Cox.tors, z, pow_succ, succ_nsmul', add_assoc] using k
    · exact update_of_ne ne _ e ▸ ((mod D).tors ..).bot (D.deg i c) k
  have near (e) : Tiny 𝓕 fun D => quot (Z D e w) ((D.cuts t).B w) := by
    obtain ⟨l, k⟩ := (far e w (d.le m)).exists
    induction l with
    | zero => simpa using k
    | succ l ih =>
      rw [succ_nsmul, ← add_assoc] at k
      exact ih (((d.plain (d.up m l) 0 pos).add (.sum _ fun _ _ => k)).mono fun D => (mod D).quot_le (D.deg none) inf_le_left fun c s m =>
        ⟨D.isMod.top (D.deg _ c) m.1, (mem_iInf _).2 fun b => ((mod D).tors ..).bot (D.deg _ c) ((mem_iInf _).1 m.2 b)⟩)
  obtain ⟨c, fin, b⟩ := size w ((Finset.sum_nonneg fun _ _ => dir_nonneg _).trans (d.le m))
  refine ENNReal.tendsto_nhds_zero.2 fun ε p => ?_
  obtain ⟨l, l₀, big⟩ := ENNReal.exists_nat_pos_mul_gt (ENNReal.half_pos p.ne').ne' (ENNReal.mul_ne_top (ENNReal.natCast_ne_top h) fin)
  filter_upwards [b, ENNReal.tendsto_nhds_zero.1 (near fun _ => l) _ (ENNReal.half_pos p.ne')] with D b z
  have k := ENNReal.div_le_div_right ((mod D).mul_kerDim_le (D.deg i) (fun c j => D.least i t c j w max) l) D.U
  rw [ENNReal.add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc] at k
  refine (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 l₀.ne') (ENNReal.natCast_ne_top l)).1 (k.trans ?_)
  rw [← ε.add_halves, mul_add]
  exact add_le_add (by grw [← big, ← b]; gcongr _ * (?_ / _); exact quot_mono le_rfl (le_sup_left.trans (le_hull _))) (mul_le_mul_right z _)

theorem Depth.insert (d : Depth 𝓕 t W n) (pos : 0 < n) {i} (max : ∀ j ∈ t, j < i) : Depth 𝓕 (insert i t) {w ∈ W | w - dir (some i) ∈ W} (n - 1) := by
  have no : i ∉ t := fun m => (max i m).false
  have step {j w k} (m : ∀ s : Finset (Fin h), w - dir (some i) + #s • dir j ∈ W)
      (a : Tiny 𝓕 (·.coh t j w k)) (b : Tiny 𝓕 (·.coh t j (w - dir (some i)) (k + 1))) :
      Tiny 𝓕 (·.coh (Insert.insert i t) j w k) := ((a.add b).add (.sum .univ fun (s : Finset (Fin h)) _ => d.ker size pos max (m s))).mono fun D => by
    simpa only [coh, cuts, Cox.cuts_cons no, sub_add_cancel, Finset.sum_const] using!
      (D.isMod.cuts (dir <| some ·) D.x t).coh_cut_le (D.deg j) (D.deg_x i) (w - dir (some i)) k
  have le {w} : ∑ j ∈ Insert.insert i t, dir (some j) ≤ w ↔ ∑ j ∈ t, dir (some j) ≤ w - dir (some i) := by rw [Finset.sum_insert no, le_sub_iff_add_le']
  refine ⟨fun m l => ⟨d.up m.1 l, sub_add_eq_add_sub (α := Option I → ℤ) .. ▸ d.up m.2 l⟩, fun m => le.2 (d.le m.2),
    fun m k l => step (fun _ => d.up m.2 _) (d.plain m.1 _ (by omega)) (d.plain m.2 _ (by omega)), fun l => ?_⟩
  filter_upwards [d.far (le.1 l), d.far ((le.1 l).trans (sub_le_self _ (dir_nonneg _))), eventually_all.2 fun j => eventually_all.2
    fun s : Finset (Fin h) => d.far (le_add_of_le_of_nonneg (le.1 l) (nsmul_nonneg (dir_nonneg j) #s))] with l a b c
  simp only [add_right_comm _ _ (l • dir none), sub_add_eq_add_sub _ _ (l • dir none)] at c
  rw [sub_add_eq_add_sub] at a
  exact ⟨⟨b.1, a.1⟩, fun j k l => step (c _ · |>.1) (b.2 j _ (by omega)) (a.2 j _ (by omega))⟩

theorem Depth.cube (d : Depth 𝓕 ∅ W (Fintype.card I)) (m : ∀ s : Finset I, ∑ i ∈ s, dir (some i) ∈ W) {k : ℤ} (lt : k < Fintype.card I) :
    Tiny 𝓕 fun D => D.C.coh D.N 1 (dir <| some ·) (fun i _ => D.x i) 0 k := by
  have all (t : Finset I) : ∃ W, Depth 𝓕 t W (Fintype.card I - #t) ∧ ∀ s ⊇ t, ∑ i ∈ s, dir (some i) ∈ W := by
    induction t using Finset.induction_on_max with
    | empty => exact ⟨W, by simpa, fun s _ => m s⟩
    | insert i t max ih =>
      have no : i ∉ t := fun m => (max i m).false
      obtain ⟨W, d, m⟩ := ih
      rw [Finset.card_insert_of_notMem no, Nat.cast_succ, ← sub_sub]
      exact ⟨_, d.insert size (by simpa using Finset.card_lt_univ_of_notMem no) max, fun s l =>
        ⟨m s (by grind), Finset.sum_erase_eq_sub (f := (dir <| some ·)) (l (Finset.mem_insert_self i t)) ▸ m _ (by grind)⟩⟩
  have s := Tiny.sum {p : Finset I × Finset I × I | p.2.1 ⊆ p.1 ∧ ∀ j ∈ p.2.1, j < p.2.2} fun p o => have o := (Finset.mem_filter.1 o).2
    (all p.2.1).elim fun _ d => d.1.ker size (by simpa using Finset.card_lt_univ_of_notMem fun m => (o.2 _ m).false) o.2 (d.2 _ o.1)
  refine Tiny.mono (f := fun D => Fintype.card I * (2 ^ Fintype.card I * ?_)) ?_ fun D => D.isMod.coh_le_kerDim D.deg_x (fun s t l i _ o => ?_) lt
  · exact ∑ p : Finset I × Finset I × I with p.2.1 ⊆ p.1 ∧ ∀ j ∈ p.2.1, j < p.2.2, D.ker p.2.1 p.2.2 (∑ i ∈ p.1, dir (some i))
  · simpa only [Tiny, mul_zero, mul_assoc, mul_div_assoc] using ENNReal.Tendsto.const_mul (a := Fintype.card I * 2 ^ Fintype.card I) s (.inr (by finiteness))
  · exact le_trans (by rw [zero_add]; rfl) (Finset.single_le_sum (a := (s, t, i)) (fun _ _ => bot_le) (by simpa [l]))

end Deep

open Deep in
theorem eventually_deep {h : ℕ} (c : (Option I → ℤ) → ℝ) {W W' : Set (Option I → ℤ)} (up : ∀ w ∈ W, 0 ≤ w ∧ ∀ l : ℕ, w + l • dir none ∈ W)
    (far : ∀ w ≥ 0, ∀ᶠ l : ℕ in atTop, w + l • dir none ∈ W ∩ W') (m : ∀ s : Finset I, ∑ i ∈ s, dir (some i) ∈ W) {ε} (p : 0 < ε) :
    ∃ (L : Finset (Option I → ℤ)) (δ : ℝ), 0 < δ ∧ ∀ D : Deep K I h, (∀ w ∈ L, 0 ≤ w → quot (D.N.A w) (D.N.B w) ≤ .ofReal (c w) * D.U) →
      (∀ w ∈ L, ∀ i, w ∈ i.elim W (fun _ => W') → ∀ k < (Fintype.card I : ℤ), D.C.coh D.N 1 (fun _ => dir i) (fun c _ => D.q i c) w k ≤ .ofReal δ * D.U) →
        ∀ k < Fintype.card I, D.C.coh D.N 1 (dir <| some ·) (fun i _ => D.x i) 0 k / D.U ≤ ε := by
  by_contra! no
  choose D size small k lt big using fun (a : Finset (Option I → ℤ) × ℕ) => no a.1 (1 / (a.2 + 1)) Nat.one_div_pos_of_nat
  have mem (w) : ∀ᶠ a : Finset (Option I → ℤ) × ℕ in atTop ×ˢ atTop, w ∈ a.1 := by
    simpa using (eventually_ge_atTop ({w} : Finset _)).prod_inl (atTop : Filter ℕ)
  have tiny {w} (i : Option I) (m : w ∈ i.elim W fun _ => W') (k) (l : k < (Fintype.card I : ℤ)) : Tiny ((atTop ×ˢ atTop).map D) (·.coh ∅ i w k) :=
    tendsto_map' <| tendsto_nhds_bot_mono (by simpa using! ENNReal.tendsto_ofReal ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_snd (f := (atTop : Filter (Finset (Option I → ℤ))))))) <| (mem w).mono fun a o => ENNReal.div_le_of_le_mul <| by
      simpa [Deep.coh, (D a).isMod.cuts_empty] using small a w o i m k l
  have d : Depth ((atTop ×ˢ atTop).map D) ∅ W (Fintype.card I) :=
    ⟨fun m => (up _ m).2, fun m => (up _ m).1, tiny none, fun l => (far _ l).mono fun _ m => ⟨m.1, fun i => tiny (some i) m.2⟩⟩
  obtain ⟨a, l⟩ := (eventually_map.1 ((eventually_all_finset (.range (Fintype.card I))).2 fun k l => ENNReal.tendsto_nhds_zero.1 (d.cube (k := k)
    (fun w z => ⟨.ofReal (c w), by simp, eventually_map.2 ((mem w).mono fun a o => by exact ENNReal.div_le_of_le_mul (size a w o z))⟩) m (by simpa using l)) ε p)).exists
  exact (big a).not_ge (l _ (Finset.mem_range.2 (lt a)))

end SteinbergForms.Scalar
