import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Skoda

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Grand.Limit RamanujanBound Finset Filter TensorProduct

section
variable {A A' σ : Type} [Ring A] [Ring A'] [LinearOrder σ] {x : σ → Subring.center A} {N N' E : ℕ → AddSubgroup A}

def IsExact (x : σ → Subring.center A) (N : ℕ → AddSubgroup A) : Prop :=
  ∀ c : _ → A, (∀ T, c T ∈ N #T) → Koszul.d x c = 0 → ∃ b : _ → A, (∀ T, b T ∈ N #T) ∧ Koszul.d x b = c

def Raises (x : σ → Subring.center A) (N : ℕ → AddSubgroup A) : Prop := ∀ i n, ∀ s ∈ N n, x i * s ∈ N (n + 1)

theorem Raises.mem (h : Raises x N) {c : _ → A} (m : ∀ T, c T ∈ N #T) (T) : Koszul.d x c T ∈ N #T :=
  sum_mem fun i k => zsmul_mem (card_erase_add_one k ▸ h i _ _ (m _)) _

theorem IsExact.sup (a : IsExact x N) (b : IsExact x N') (e : IsExact x E) (r : Raises x N) (r' : Raises x N') (eq : ∀ n, N n ⊓ N' n = E n) : IsExact x (N ⊔ N') := by
  intro c m z
  obtain rfl := funext eq
  choose u i v j k using fun T => AddSubgroup.mem_sup.1 (m T)
  obtain rfl : u + v = c := funext k
  rw [map_add] at z
  obtain ⟨w, m, k⟩ := e (Koszul.d x u) (fun T => ⟨r.mem i T, eq_neg_of_add_eq_zero_left z ▸ (N' _).neg_mem (r'.mem j T)⟩) (Koszul.d_d ..)
  obtain ⟨s, i, p⟩ := a (u - w) (fun T => sub_mem (i T) (m T).1) (by rw [map_sub, k, sub_self])
  obtain ⟨t, j, q⟩ := b (w + v) (fun T => add_mem (m T).2 (j T)) (by rw [map_add, k, z])
  exact ⟨s + t, fun T => AddSubgroup.add_mem_sup (i T) (j T), by rw [map_add, p, q]; abel⟩

variable [Algebra ℚ A] [Algebra ℚ A'] {U U' : AddSubgroup A} {W W' : AddSubgroup A'}

def tens (U : AddSubgroup A) (W : AddSubgroup A') : AddSubgroup (A ⊗[ℚ] A') := .closure (Set.image2 (· ⊗ₜ ·) U W)

theorem tmul_mem {a b} (i : a ∈ U) (j : b ∈ W) : a ⊗ₜ b ∈ tens U W := AddSubgroup.subset_closure ⟨a, i, b, j, rfl⟩
theorem tens_le {N} : tens U W ≤ N ↔ ∀ a ∈ U, ∀ b ∈ W, a ⊗ₜ b ∈ N := (AddSubgroup.closure_le _).trans Set.image2_subset_iff
theorem tens_mono (a : U ≤ U') (b : W ≤ W') : tens U W ≤ tens U' W' := tens_le.2 fun _ i _ j => tmul_mem (a i) (b j)

def IsSpace (U : AddSubgroup A) : Prop := ∃ V : Submodule ℚ A, V.toAddSubgroup = U

theorem exists_proj : IsSpace U → IsSpace U' → ∃ f : A →ₗ[ℚ] A, (∀ a ∈ U, f a = a) ∧ ∀ a ∈ U', f a ∈ U ⊓ U' := by
  rintro ⟨U, rfl⟩ ⟨U', rfl⟩
  obtain ⟨C, d, e⟩ := IsModularLattice.exists_disjoint_and_sup_eq (inf_le_right : U ⊓ U' ≤ U')
  obtain ⟨C', l, c⟩ := (show Disjoint C U by rw [disjoint_iff, ← d.eq_bot, inf_assoc, inf_of_le_right (le_sup_right.trans e.le), inf_comm]).exists_isCompl
  have fix (a) (m : a ∈ U) : U.projection C' c.symm a = a := U.projection_apply_left c.symm ⟨a, m⟩
  refine ⟨_, fix, fun a m => ?_⟩
  obtain ⟨a, i, b, j, rfl⟩ := Submodule.mem_sup.1 (e.ge m)
  rwa [map_add, fix a i.1, (U.projection_apply_eq_zero_iff _).2 (l j), add_zero]

theorem tens_inf (a : IsSpace U) (a' : IsSpace U') (b : IsSpace W) (b' : IsSpace W') : tens U W ⊓ tens U' W' ≤ tens (U ⊓ U') (W ⊓ W') := fun p m => by
  obtain ⟨⟨f, x, y⟩, g, x', y'⟩ := And.intro (exists_proj a a') (exists_proj b b')
  have e : map f g p = p := (tens_le (N := (map f g).toAddMonoidHom.eqLocus (.id _))).2 (fun a i b j => congrArg₂ (· ⊗ₜ[ℚ] ·) (x a i) (x' b j)) m.1
  exact e ▸ (tens_le (N := .comap (map f g).toAddMonoidHom (tens (U ⊓ U') (W ⊓ W')))).2 (fun a i b j => tmul_mem (y a i) (y' b j)) m.2

variable (A') in
@[simps] def left (x : Subring.center A) : Subring.center (A ⊗[ℚ] A') := ⟨x.1 ⊗ₜ 1, Subring.mem_center_iff.2 fun p => by
  induction p <;> simp [*, mul_add, add_mul, Subring.mem_center_iff.1 x.2]⟩

theorem Raises.tens (h : Raises x N) : Raises (left A' <| x ·) fun n => tens (N n) W := fun i n _ m =>
  (tens_le (N := .comap (.mulLeft (left A' (x i)).1) (Finer.tens (N (n + 1)) W))).2 (fun a k b j => by simpa using tmul_mem (h i n a k) j) m

theorem IsExact.tens [Finite σ] (h : IsExact x N) (space : ∀ n, IsSpace (N n)) : IsSpace W → IsExact (left A' <| x ·) fun n => tens (N n) W := by
  rintro ⟨W, rfl⟩ c m z
  let β := Module.Free.chooseBasis ℚ W
  choose f eq using fun i => LinearMap.exists_extend (β.coord i)
  let φ (i) : A ⊗[ℚ] A' →+ A := ((TensorProduct.rid ℚ A).toLinearMap ∘ₗ (f i).lTensor A).toAddMonoidHom
  have key {n p} (m : p ∈ Finer.tens (N n) W.toAddSubgroup) : ∀ᶠ s in atTop, ∑ i ∈ s, φ i p ⊗ₜ (β i).1 = p := by
    induction m using AddSubgroup.closure_induction with
    | mem _ m =>
      obtain ⟨a, -, b, m, rfl⟩ := m
      filter_upwards [eventually_ge_atTop (β.repr ⟨b, m⟩).support] with s l
      have := congr(a ⊗ₜ[ℚ] $((Finsupp.sum_of_support_subset _ l (fun i t => t • β i) (by simp)).symm.trans (β.linearCombination_repr ⟨b, m⟩)).1)
      simpa [φ, show ∀ i, f i b = _ from fun i => congr($(eq i) ⟨b, m⟩), tmul_sum, smul_tmul'] using this
    | zero => simp
    | add _ _ _ _ a b => filter_upwards [a, b] with s a b; simp only [map_add, add_tmul, sum_add_distrib, a, b]
    | neg _ _ a => simpa [neg_tmul] using a
  have mem (i T) : φ i (c T) ∈ N #T := (tens_le (N := .comap (φ i) _)).2 (fun a k b _ => by
    obtain ⟨V, e⟩ := space #T
    rw [← e] at k ⊢; exact V.smul_mem (f i b) k) (m T)
  choose b mem eq using fun i => h (φ i ∘ c) (mem i) (funext fun T => by
    rw [← Tests.map_koszul (φ i) (x := (left A' <| x ·)) fun j p => by induction p <;> simp_all [φ, Subring.smul_def], z]; exact map_zero _)
  obtain ⟨s, all⟩ := (eventually_all.2 fun T => key (m T)).exists
  refine ⟨∑ i ∈ s, fun T => b i T ⊗ₜ (β i).1, fun T => by rw [Finset.sum_apply]; exact sum_mem fun i _ => tmul_mem (mem i T) (β i).2, funext fun T => ?_⟩
  rw [map_sum, Finset.sum_apply, ← all T]
  exact sum_congr rfl fun i _ => (Tests.map_koszul ((mk ℚ A A').flip (β i).1).toAddMonoidHom (x := x) (by simp [Subring.smul_def]) (b i) T).symm.trans (by rw [eq]; rfl)

end

variable {P P' A A' σ : Type} [Divisors P] [Divisors P'] [Ring A] [Ring A'] [Algebra ℚ A] [Algebra ℚ A'] [LinearOrder σ] [Finite σ] {d d' : ℕ}

structure IsWhole (F : Tests.Filtration (convex P) d A) : Prop where
  zero : F.X = 0
  rat (q : ℚ) : algebraMap ℚ A q ∈ F.sec 0

variable {F : Tests.Filtration (convex P) d A} {F' : Tests.Filtration (convex P') d' A'} {Q L u : P → ℝ} {Q' v : P' → ℝ} {x : σ → Subring.center A}

theorem IsWhole.space (h : IsWhole F) (D) : IsSpace (F.sec D) := ⟨⟨(F.sec D).toAddSubmonoid, fun q _ m => by simpa [Algebra.smul_def] using F.mul (h.rat q) m⟩, rfl⟩

theorem raises (m : ∀ i, (x i).1 ∈ F.sec L) : Raises x fun n => F.sec (Q + n • L) := fun i _ _ k => sec_congr (F.mul (m i) k)

theorem IsWhole.step (h : IsWhole F) (q : IsConvex Q) (m : u ∈ units P) {a b : ℤ} (l : a ≤ b) : ∃ D, (∀ i ∈ Icc a b, Q + u⁺ + i • u ≤ D) ∧
    F.sec D ⊓ F.sec (Q + u⁺ + (b + 1) • u) ≤ F.sec (Q + (b + 1) • u) := by
  have pos : (0 : ℝ) ≤ b + 1 - a := by linarith [show (a : ℝ) ≤ b from mod_cast l]
  refine ⟨Q + (b + 1) • u + (b + 1 - a : ℝ) • (-u)⁺, fun i k p => ?_, fun s k => sec_inf h.zero (q.plus (Divisors.unit_mem (zsmul_mem m _)))
    (Divisors.smul_mem pos (convex_pos (neg_mem m))) (convex_pos m) (funext fun p => ?_) k.1 (sec_congr k.2)⟩
  · have : (a : ℝ) ≤ i ∧ (i : ℝ) ≤ b := mod_cast mem_Icc.1 k
    obtain z | z := le_total (u p) 0 <;> simp [posPart_def, z] <;> nlinarith
  · obtain z | z := le_total (u p) 0 <;> simp [posPart_def, z, mul_nonpos_of_nonneg_of_nonpos pos]

theorem exact_chain (h : IsWhole F) (h' : IsWhole F') (mem : ∀ i, (x i).1 ∈ F.sec L) (c : IsConvex L) (exact : ∀ Q, IsConvex Q → IsExact x fun n => F.sec (Q + n • L))
    (q : IsConvex Q) (q' : IsConvex Q') (m : u ∈ units P) (m' : v ∈ units P') :
    IsExact (left A' <| x ·) fun n => ⨆ i : ℤ, tens (F.sec (Q + u⁺ + i • u + n • L)) (F'.sec (Q' + v⁺ + i • v)) := by
  set N := fun (i : ℤ) (n : ℕ) => tens (F.sec (Q + u⁺ + i • u + n • L)) (F'.sec (Q' + v⁺ + i • v))
  have one (i) : IsExact (left A' <| x ·) (N i) := (exact _ ((q.plus (convex_pos m)).plus (Divisors.unit_mem (zsmul_mem m i)))).tens (fun _ => h.space _) (h'.space _)
  have up (i) : Raises (left A' <| x ·) (N i) := (raises mem).tens
  have key {a b : ℤ} (l : a ≤ b) : IsExact (left A' <| x ·) fun n => ⨆ i ∈ Icc a b, N i n := by
    induction b, l using Int.leInduction with
    | base => simpa using one a
    | succ b l ih =>
      simp only [← insert_Icc_right_eq_Icc_add_one (by omega : a ≤ b + 1), Finset.iSup_insert, sup_comm (N _ _)]
      refine ih.sup (one _) ((exact _ (q.plus (Divisors.unit_mem (zsmul_mem m (b + 1))))).tens (fun _ => h.space _) (h'.space (Q' + (b + 1) • v)))
        (fun j n => (iSup₂_le fun i k s m => le_iSup₂ (f := fun i _ => N i (n + 1)) i k (up i j n s m) : _ ≤ AddSubgroup.comap (.mulLeft (left A' (x j)).1) (⨆ i ∈ Icc a b, N i (n + 1)))) (up _) fun n => le_antisymm ?_ ?_
      · obtain ⟨⟨D, x, y⟩, D', x', y'⟩ := And.intro (h.step (q.plus (c.nsmul' n)) m l) (h'.step q' m' l)
        exact (inf_le_inf (iSup₂_le fun i k => tens_mono (fun _ m => sec_mono (sec_congr m) (x i k)) fun _ m => sec_mono m (x' i k))
          (tens_mono (U' := F.sec (Q + n • L + u⁺ + (b + 1) • u)) (fun _ m => sec_congr m) le_rfl)).trans
            ((tens_inf (h.space _) (h.space _) (h'.space _) (h'.space _)).trans (tens_mono (y.trans fun _ m => sec_congr m) y'))
      refine le_inf (le_iSup₂_of_le b (by simpa) ?_) ?_ <;> refine tens_mono (fun _ m => sec_mono m fun p => ?_) fun _ m => sec_mono m fun p => ?_ <;>
        simp [posPart_def] <;> grind
  intro c m z
  have big {n p} (m : p ∈ ⨆ i, N i n) : ∀ᶠ b in atTop, p ∈ ⨆ i ∈ Icc (-b) b, N i n :=
    AddSubgroup.iSup_induction _ (C := fun p => ∀ᶠ b in atTop, p ∈ ⨆ i ∈ Icc (-b) b, N i n) m
      (fun i _ m => (eventually_ge_atTop |i|).mono fun b l => le_iSup₂ (f := fun i _ => N i n) i (mem_Icc.2 (abs_le.1 l)) m) (.of_forall fun _ => zero_mem _)
      fun _ _ a b => (a.and b).mono fun _ k => add_mem k.1 k.2
  obtain ⟨b, pos, m⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun T => big (m T))).exists
  exact (key (neg_le_self pos) c m z).imp fun _ => .imp_left fun m T => iSup₂_le_iSup (· ∈ Icc (-b) b) (N · #T) (m T)

end FormsAsCovers.Summit.Fibres.Finer
