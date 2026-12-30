import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Algebra

noncomputable section

namespace FormsAsCovers.Summit.Products

open CategoryTheory RamanujanBound Finset Summit.Model

section
variable {C M G σ τ : Type*} [CommRing C] [AddCommGroup M] [Module C M] [AddCommGroup G] [LinearOrder σ] [LinearOrder τ]

theorem zigzag (D E : M →ₗ[C] M) (U : ℕ → AddSubgroup M) (comm : ∀ c, D (E c) = E (D c)) (dd : ∀ c, D (D c) = 0) (ee : ∀ c, E (E c) = 0) (zero : ∀ c ∈ U 0, c = 0)
    (left : ∀ p, ∀ c ∈ U p, D c ∈ U p) (up : ∀ p, ∀ c ∈ U p, E c ∈ U (p + 1)) (rows : ∀ p, ∀ c ∈ U p, D c = 0 → ∃ b ∈ U p, D b = c) (p : ℕ)
    (below : ∀ q < p, ∀ c ∈ U (q + 1), E c = 0 → ∃ b ∈ U q, E b = c) :
    ∀ c ∈ U (p + 1), ∀ b ∈ U p, E b = D c → ∃ a, ∃ b ∈ U (p + 1), E a + D b = c := by
  induction p with
  | zero => exact fun c m b k e => ⟨0, by simpa using rows _ c m (by simp [← e, zero b k])⟩
  | succ p ih =>
    intro c m b k e
    obtain ⟨x, hx, ex⟩ := below p (by simp) _ (left _ _ k) (by rw [← comm, e, dd])
    obtain ⟨y, a, ha, rfl⟩ := ih (fun q l => below q (by omega)) b k x hx ex
    obtain ⟨b, hb, f⟩ := rows _ _ (sub_mem m (up _ _ ha)) (by simp [← e, ee, comm])
    exact ⟨a, b, hb, by simp [f]⟩

def IsKoszul (V : G → AddSubgroup M) (z : σ → C) (f g : G) : Prop :=
  ∀ c : Finset σ → M, (∀ T, c T ∈ V (g + #T • f)) → Koszul.d z c = 0 → ∃ b : Finset σ → M, (∀ T, b T ∈ V (g + #T • f)) ∧ Koszul.d z b = c

theorem koszul_level (z : σ → C) (c : Finset σ → M) (p : ℕ) :
    Koszul.d z (fun T => if #T + 1 = p then c T else 0) = fun T => if #T = p then Koszul.d z c T else 0 := by
  ext T; rw [Koszul.d_apply, sum_congr rfl fun i m => by rw [card_erase_add_one m]]
  split <;> simp [Koszul.d_apply]

variable {V : G → AddSubgroup M} {z : σ → C} {t : τ → C} {f g h : G} {Δ : Set G}

theorem koszul_mem (deg : ∀ i a, ∀ v ∈ V a, z i • v ∈ V (a + f)) {c : Finset σ → M} (m : ∀ T, c T ∈ V (g + #T • f)) (T) : Koszul.d z c T ∈ V (g + #T • f) :=
  sum_mem fun i k => zsmul_mem (by rw [← card_erase_add_one k, succ_nsmul, ← add_assoc]; exact deg i _ _ (m _)) _

theorem isKoszul_of_nilpotent [Finite σ] [Finite τ] (dz : ∀ i a, ∀ v ∈ V a, z i • v ∈ V (a + f)) (dt : ∀ i a, ∀ v ∈ V a, t i • v ∈ V (a + h))
    (add : ∀ g ∈ Δ, ∀ n : ℕ, g + n • f ∈ Δ ∧ g + n • h ∈ Δ) (exact : ∀ g ∈ Δ, IsKoszul V t h g)
    (graded : ∀ g b, (∀ T, Koszul.d z b T ∈ V (g + #T • f)) → ∃ a : Finset σ → M, (∀ T, a T ∈ V (g + #T • f)) ∧ Koszul.d z a = Koszul.d z b)
    (nil : ∀ i (c : Finset σ → M), Koszul.d z c = 0 → ∃ n : ℕ, t i ^ n • c ∈ (Koszul.d z).range) (m : g ∈ Δ) : IsKoszul V z f g := by
  have key (p : ℕ) : ∀ g ∈ Δ, ∀ c : Finset σ → M, (∀ T, c T ∈ V (g + #T • f)) → (∀ T, #T ≠ p → c T = 0) → Koszul.d z c = 0 → c ∈ (Koszul.d z).range := by
    induction p using Nat.strong_induction_on with | _ p ih
    have sharp {g q} {c : Finset σ → M} (a : ∀ T, c T ∈ V (g + #T • f)) (l : ∀ T, #T ≠ q → c T = 0) (r : c ∈ (Koszul.d z).range) :
        ∃ b : Finset σ → M, (∀ T, b T ∈ V (g + #T • f) ∧ (#T + 1 ≠ q → b T = 0)) ∧ Koszul.d z b = c := by
      obtain ⟨b, rfl⟩ := r
      obtain ⟨x, hx, e⟩ := graded g b a
      refine ⟨fun T => if #T + 1 = q then x T else 0, fun T => ?_, ?_⟩
      · dsimp only; split <;> simp [*]
      · rw [koszul_level, e]; ext T; split; exacts [rfl, (l T ‹_›).symm]
    have socle {g} (m : g ∈ Δ) {c : Finset σ → M} (a : ∀ T, c T ∈ V (g + #T • f)) (l : ∀ T, #T ≠ p → c T = 0) (k : ∀ i, t i • c ∈ (Koszul.d z).range) :
        c ∈ (Koszul.d z).range := by
      let U (q : ℕ) : AddSubgroup (Finset τ → Finset σ → M) :=
        { carrier := {c | ∀ S T, c S T ∈ V (g + #S • h + #T • f) ∧ (#T + 1 ≠ q → c S T = 0)}
          zero_mem' := by simp
          add_mem' x y S T := ⟨add_mem (x S T).1 (y S T).1, fun n => by simp [(x S T).2 n, (y S T).2 n]⟩
          neg_mem' := by simp }
      have swap (c : Finset τ → Finset σ → M) (S T) : Koszul.d t c S T = Koszul.d t (c · T) S := by simp [Koszul.d_apply]
      have left q c (m : c ∈ U q) : Koszul.d t c ∈ U q := fun S T => by
        rw [swap, add_right_comm]
        exact ⟨koszul_mem dt (fun S => add_right_comm g .. ▸ (m S T).1) S, fun n => by simp [Koszul.d_apply, (m _ T).2 n]⟩
      have mem : Pi.single ∅ c ∈ U (p + 1) := fun S T => by
        by_cases e : S = ∅
        exacts [by simpa [e] using ⟨a T, l T⟩, by simp [e]]
      choose b hb e using fun S => sharp (q := p) (left _ _ mem S · |>.1) (fun T n => (left _ _ mem S T).2 (by simpa))
        (sum_mem fun i _ => zsmul_mem (by rw [Pi.single_apply]; split; exacts [k i, by simp]) _)
      obtain ⟨x, y, -, e⟩ := zigzag (Koszul.d t) ((Koszul.d z).compLeft _) U (fun c => Koszul.d_comp t (Koszul.d z) c) (Koszul.d_d t) (fun _ => funext fun _ => Koszul.d_d z _)
        (fun c m => funext₂ fun S T => (m S T).2 (by simp)) left
        (fun q c m S T => ⟨koszul_mem dz (m S · |>.1) T, fun n => sum_eq_zero fun i k => by simp [(m S (T.erase i)).2 (by rw [card_erase_add_one k]; omega)]⟩)
        (fun q c k e => by
          choose b hb eb using fun T => exact _ (add g m #T).1 (c · T) (fun S => add_right_comm g .. ▸ (k S T).1) (by ext S; simp [← swap, e])
          refine ⟨fun S T => if #T + 1 = q then b T S else 0, fun S T => ?_, funext₂ fun S T => ?_⟩
          · dsimp only; rw [add_right_comm]; split <;> simp [hb, *]
          · rw [swap]; by_cases n : #T + 1 = q
            exacts [by simp [n, eb], by simp [n, Koszul.d_apply, (k S T).2 n]]) p
        (fun q lt c k e => by
          have l S T (n : #T ≠ q) := (k S T).2 (by simpa)
          choose b hb eb using fun S => sharp (k S · |>.1) (l S) (ih q lt _ (add g m #S).2 _ (k S · |>.1) (l S) (congrFun e S))
          exact ⟨b, hb, funext eb⟩) _ mem b hb (funext e)
      exact ⟨x ∅, by simpa [Koszul.d_apply t] using congrFun e ∅⟩
    intro g m c a l cycle
    obtain ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := .span (.range t)) (J := (Koszul.d z).range.comap (.toSpanSingleton C _ c))
      (Ideal.span_le.2 (Set.range_subset_iff.2 (nil · c cycle))) (Submodule.fg_span (Set.finite_range t))
    clear cycle
    induction n generalizing g c with
    | zero => simpa using le (x := 1) (by simp)
    | succ n step =>
      refine socle m a l fun i => step _ (add g m 1).2 _ (fun T => by rw [one_smul, add_right_comm]; exact dt i _ _ (a T)) (fun T k => by simp [l T k]) fun x k => ?_
      rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_smul]
      exact le (pow_succ (Ideal.span (.range t)) n ▸ Ideal.mul_mem_mul k (Ideal.subset_span (Set.mem_range_self i)))
  intro c a cycle
  have := Fintype.ofFinite σ
  obtain ⟨b, rfl⟩ : c ∈ (Koszul.d z).range := by
    convert sum_mem (t := range (Fintype.card σ + 1)) fun p _ => key p g m (fun T => if #T + 1 = p + 1 then c T else 0)
      (fun T => by split <;> simp [a]) (fun T n => by simp [n]) (by rw [koszul_level, cycle]; ext; simp)
    ext T; simp [Nat.lt_succ_iff, card_le_univ]
  exact graded g b a

end

variable {G B S R σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  (M : GrMod 𝒜 (ModuleCat.{0} R)) {a b e f g : G} {x : B} [LinearOrder σ] [Fintype σ] {z : σ → Subring.center B}

def Whole : Type := ∀ g, M.obj g deriving AddCommGroup

namespace Whole

def row (g : G) : Whole M →+ M.obj g := Pi.evalAddMonoidHom (M.obj ·) g

def of (g : G) : M.obj g →+ Whole M := .single (M.obj ·) g

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
@[ext] theorem ext {v w : Whole M} (h : ∀ g, row M g v = row M g w) : v = w := funext h

def shift (e : G) : B →+ AddMonoid.End (Whole M) :=
  .mk' (fun x => AddMonoidHom.pi fun b => (M.act (b - e) b x).hom.toAddMonoidHom.comp (row M (b - e))) fun x y =>
    AddMonoidHom.ext fun v => funext fun b => congr($(map_add (M.act (b - e) b) x y) (row M _ v))

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem row_shift (h : a + e = b) (v) : row M b (shift M e x v) = M.act a b x (row M a v) := by obtain rfl := eq_sub_of_add_eq h; rfl

def action : B →+* AddMonoid.End (Whole M) := (DirectSum.toSemiring (A := (𝒜 ·)) (fun e => (shift M e).comp (AddSubmonoidClass.subtype _))
  (AddMonoidHom.ext fun v => ext M fun g => (row_shift M (add_zero g) v).trans congr($(M.act_one g) (row M g v)))
  fun {e f} x y => AddMonoidHom.ext fun v => ext M fun g => by
    change M.act _ g (x.1 * y.1) (row M _ v) = M.act _ g x.1 (row M (g - e) (shift M f y.1 v))
    rw [row_shift M (a := g - (e + f)) (by abel), M.act_mul g x.1 y.2 (b := g - e) (by abel)]; rfl).comp (DirectSum.decomposeRingEquiv 𝒜).toRingHom

instance instModule : Module B (Whole M) := .compHom _ (action M)

variable {M}

theorem row_smul (m : x ∈ 𝒜 e) (h : a + e = b) (v) : row M b (x • v) = M.act a b x (row M a v) := by
  have : action M x = shift M e x := by
    rw [action, RingHom.comp_apply]; erw [DirectSum.decompose_of_mem 𝒜 m, DirectSum.toSemiring_of]; rfl
  rw [← row_shift M h, ← this]; rfl

omit [AddSubgroupClass S B] [GradedRing 𝒜] in
@[simp] theorem row_of (v) : row M g (of M g v) = v := Pi.single_eq_same (M := (M.obj ·)) g v

omit [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem row_of_ne (h : b ≠ a) (v) : row M b (of M a v) = 0 := Pi.single_eq_of_ne (M := (M.obj ·)) h v

omit [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem of_injective : Function.Injective (of M g) := Function.LeftInverse.injective row_of

theorem smul_of (m : x ∈ 𝒜 e) (h : a + e = b) (v) : x • of M a v = of M b (M.act a b x v) := by
  ext g; by_cases k : g = b
  · subst k; simp [row_smul m h]
  · rw [row_smul m (sub_add_cancel g e), row_of_ne k, row_of_ne fun e => k (by simp [← h, ← e]), map_zero]

variable (M) in
abbrev rows (g : G) : AddSubgroup (Whole M) := (of M g).range

theorem smul_mem (m : x ∈ 𝒜 e) (a) : ∀ v ∈ rows M a, x • v ∈ rows M (a + e) := by rintro _ ⟨v, rfl⟩; exact ⟨_, (smul_of m rfl v).symm⟩

omit [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem of_row {v} : v ∈ rows M g → of M g (row M g v) = v := by rintro ⟨v, rfl⟩; simp

variable (M z) in
abbrev diff (f g : G) := block M (g + #· • f) (g + #· • f) fun U T => (Koszul.coef z U T).1

variable (deg : ∀ i, (z i).1 ∈ 𝒜 f)

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem diff_apply (v U) : diff M z f g v U = ∑ i ∈ U, Koszul.sign i U • M.act _ (g + #U • f) (z i) (v (U.erase i)) := by
  have k T (y : Subring.center B) := AddMonoidHom.mk'_apply (fun y : Subring.center B => M.act (g + #T • f) (g + #U • f) y.1 (v T)) (by simp)
  simp only [block_apply, Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (U.erase i) fun T n => by simp [n.symm], ite_eq_left rfl, AddSubgroupClass.coe_zsmul, map_zsmul]; rfl

include deg

theorem d_of (v) : Koszul.d z (fun T => of M (g + #T • f) (v T)) = fun T => of M _ (diff M z f g v T) := by
  ext1 T; rw [diff_apply, map_sum, Koszul.d_apply]
  exact sum_congr rfl fun i m => by rw [map_zsmul, ← smul_of (deg i) (by rw [← card_erase_add_one m, succ_nsmul, add_assoc])]; rfl

theorem row_d (c : Finset σ → Whole M) (T) : row M (g + #T • f) (Koszul.d z c T) = diff M z f g (fun T => row M _ (c T)) T := by
  rw [diff_apply, Koszul.d_apply, map_sum]
  exact sum_congr rfl fun i m => by rw [map_zsmul, ← row_smul (deg i) (by rw [← card_erase_add_one m, succ_nsmul, add_assoc])]; rfl

theorem isKoszul_iff : IsKoszul (rows M) z f g ↔ Function.Exact (diff M z f g) (diff M z f g) := by
  refine ⟨fun h v => ⟨fun k => ?_, ?_⟩, fun h c m k => ?_⟩
  · obtain ⟨b, -, e⟩ := h (fun T => of M _ (v T)) (by simp) (by rw [d_of deg, k]; ext1; simp)
    exact ⟨fun T => row M _ (b T), funext fun T => by rw [← row_d deg, e, row_of]⟩
  · rintro ⟨w, rfl⟩; ext T
    have := congrFun (Koszul.d_d z fun T => of M (g + #T • f) (w T)) T
    rw [d_of deg, d_of deg] at this
    exact of_injective (this.trans (map_zero _).symm)
  · obtain ⟨b, e⟩ := (h fun T => row M _ (c T)).1 (funext fun T => by rw [← row_d deg, k]; simp)
    exact ⟨fun T => of M _ (b T), by simp, by rw [d_of deg, e]; exact funext fun T => of_row (m T)⟩

theorem exact_of_noZero {r} {𝔸 : Axes 𝒜 r} {Δ : Set G} (no : 𝔸.NoZero (.range (z · |>.1))) (add : ∀ g ∈ Δ, ∀ n : ℕ, g + n • f ∈ Δ ∧ g + n • 𝔸.h ∈ Δ)
    (good : ∀ g ∈ Δ, 𝔸.Good M g) (m : g ∈ Δ) : Function.Exact (diff M z f g) (diff M z f g) := by
  refine (isKoszul_iff deg).1 (isKoszul_of_nilpotent (t := 𝔸.cen) (fun i => smul_mem (deg i)) (fun i => smul_mem (𝔸.mem i)) add
    (fun g m => (isKoszul_iff (z := 𝔸.cen) 𝔸.mem).2 ?_) (fun g b k => ⟨fun T => of M (g + #T • f) (row M _ (b T)), by simp, ?_⟩) (fun i c k => ?_) m)
  · have := good_iff_exact.1 (fun n => good _ (add g m n).2) 0
    rwa [zero_smul, add_zero] at this
  · rw [d_of deg]; exact funext fun T => by rw [← row_d deg, of_row (k T)]
  · obtain ⟨n, h⟩ := no i
    obtain ⟨y, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
    choose b hb using fun j => Koszul.exists_d_eq_smul z (Ideal.subset_span (Set.mem_range_self j)) k
    refine ⟨n, ∑ j, y j • b j, ?_⟩
    change _ = 𝔸.x i ^ n • c
    rw [map_sum, ← e, sum_smul]; refine sum_congr rfl fun j _ => ?_
    rw [mul_smul]; erw [← hb]
    exact Koszul.d_comp z (DistribSMul.toLinearMap (Subring.center B) (Whole M) (y j)) _

end Whole

end FormsAsCovers.Summit.Products
