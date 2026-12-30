import Gln.GaussianModel.SteinbergForms.Lifting.Toric.BoundedDegreeIdeals
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.HilbertPolynomials
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.QuotientChain
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.HomologyLength
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.Main

noncomputable section
namespace SteinbergForms.Lifting.Toric
open CategoryTheory Limits RamanujanBound Finset Degrees Exp Scheme Steps.Net
open scoped NNRat

theorem isNet_of {J r m} {A : Levels J r} {γ : ℕ → J} {y : Fin m → A.B} (comm : ∀ k s, Commute (y k) s)
    (mem : ∀ k, ∀ j < m, y k ∈ A.sec (γ j) (γ (j + 1)) 0) (h : ∀ i, ∃ k c, A.x i = y k * c ∧ ∀ j < m, c ∈ A.sec (γ (j + 1)) (γ j) 1) : A.IsNet γ y :=
  ⟨fun k => mem k _, fun _ _ => comm .., fun i => let ⟨k, c, e, m⟩ := h i
    ⟨fun l => if l = k then c else 0, by simpa, fun _ _ => (comm ..).symm, fun l j p => by by_cases l = k <;> simp [*]⟩⟩

theorem isChain_of {G : Type} [AddCancelCommMonoid G] {A : Forms G} {r} {y : Fin r → A.B} {d} (mem : ∀ k, y k ∈ A.sec d) (comm : ∀ k s, Commute (y k) s)
    (a : G) : A.degrees.IsChain (fun j => a + j • d) y := ⟨fun k _ => Forms.mem_hom (mem k) (by rw [succ_nsmul, add_assoc]), fun _ _ => comm ..⟩

variable {n : ℕ} {Y : Scheme n} {C : LenCat ℚ} {N : Y.forms.Mod C} {W W' : ℕ} {χ : Chow n →ₗ[ℝ] ℝ} {a b c d : Weight} {s t : Y.B} {e m : Exp n}

def ann (N : Y.forms.Mod C) (d : Weight) : Submodule ℚ Y.B where
  carrier := {s | s ∈ Y.sec d ∧ ∀ a, N.act a (a + d) s = 0}
  zero_mem' := by simp
  add_mem' h k := ⟨add_mem h.1 k.1, fun a => by simp [N.act_add (Forms.mem_hom h.1 rfl) (Forms.mem_hom k.1 rfl), h.2, k.2]⟩
  smul_mem' q _ h := ⟨Submodule.smul_mem _ q h.1, fun a => by simp [N.act_smul q (Forms.mem_hom h.1 rfl), h.2]⟩

theorem act_act (N : Y.forms.Mod C) {d d'} (h : s ∈ Y.sec d) (k : t ∈ Y.sec d') (p : a + d = b) (q : b + d' = c) :
    N.act a b s ≫ N.act b c t = N.act a c (t * s) := (N.act_mul (Forms.mem_hom k q) (Forms.mem_hom h p)).symm

theorem ann_mul (h : s ∈ ann N c) (k : t ∈ Y.sec d) : s * t ∈ ann N (c + d) :=
  ⟨Y.forms.mul_mem h.1 k, fun a => by rw [add_comm c, ← add_assoc, ← act_act N k h.1 rfl rfl, h.2, comp_zero]⟩

theorem mul_ann (h : s ∈ Y.sec c) (k : t ∈ ann N d) : s * t ∈ ann N (c + d) :=
  ⟨Y.forms.mul_mem h k.1, fun a => by rw [add_comm c, ← add_assoc, ← act_act N k.1 h rfl rfl, k.2, zero_comp]⟩

def IsAnnihilatedByMonomial (N : Y.forms.Mod C) (e : Exp n) : Prop := Y.mono e ∈ ann N e.deg

theorem IsAnnihilatedByMonomial.mono (h : IsAnnihilatedByMonomial N e) (l : e ≤ m) : IsAnnihilatedByMonomial N m := by
  obtain ⟨m, rfl⟩ := exists_add_of_le l; rw [IsAnnihilatedByMonomial, deg_add, Y.mono_add]; exact ann_mul h (Y.mono_sec m)

def Segre (W : ℕ) (N : Y.forms.Mod C) : Prop := ∀ {r} (D : ℕ) (y : Fin r → Y.B), r ≤ W → D ≤ W → (∀ k, y k ∈ Y.sec D) → (∀ k s, Commute (y k) s) →
  (∀ i j, ∃ k, y k = Y.mono (pure D i j)) → ∀ a : Weight, a ≤ W → N.homology (fun j => a + j • (D : Weight)) y = 0

theorem cast_le (l : W ≤ W') : (W : Weight) ≤ W' := fun _ => Nat.cast_le.2 l

theorem Segre.mono (h : Segre W' N) (l : W ≤ W') : Segre W N := fun D y p q a b c w m => h D y (p.trans l) (q.trans l) a b c w (m.trans (cast_le l))

structure Regular (W : ℕ) (N : Y.forms.Mod C) (χ : Chow n →ₗ[ℝ] ℝ) : Prop where
  segre : Segre W N
  len {a : Weight} : a ≤ W → len (N.obj a) = χ (ch n (signed a))

theorem Regular.mono (h : Regular W' N χ) (l : W ≤ W' := by omega) : Regular W N χ := ⟨Segre.mono h.segre l, fun m => h.len (m.trans (cast_le l))⟩

theorem Regular.nonneg (h : Regular W N χ) (l : n ≤ W := by omega) : 0 ≤ χ (total n) :=
  (sum_nonneg fun a _ => h.len (le_trans (node_le a) (cast_le l)) ▸ len_nonneg _).trans (map_sum χ ..).ge

theorem Regular.abs_le (h : Regular W N χ) (r) (l : n ≤ W := by omega) : |χ r| ≤ bound r * χ (total n) := by
  have p (a : Fin n × Fin n) : 0 ≤ χ (ch n (signed (node a))) := h.len (le_trans (node_le a) (cast_le l)) ▸ len_nonneg _
  exact abs_le_bound (fun a => by rw [abs_of_nonneg (p a), total, map_sum]; exact single_le_sum (fun a _ => p a) (mem_univ a)) r

theorem exists_polynomial [NeZero n] {J} {A : Degrees Y.B J} (M : A.Mod C) (γ : Weight → J) (nW : n ≤ W)
    (h : ∀ (y : Fin n → Exp n) a d, (∀ i, (y i).deg = d) → a + n • d ≤ W → (∀ i j, ∃ k, y k ≤ pure W i j) →
      A.IsChain (fun j => γ (a + j • d)) (fun k => Y.mono (y k)) ∧ M.homology (fun j => γ (a + j • d)) (fun k => Y.mono (y k)) = 0) :
    ∃ χ : Chow n →ₗ[ℝ] ℝ, ∀ a : Weight, a ≤ W → len (M.obj (γ a)) = χ (ch n (signed a)) :=
  exists_euler (f := fun a => len (M.obj (γ a))) (Nat.cast_le.2 nW) fun a k s l => by
    have small : s ≤ W := le_trans (le_add_left (by simpa using le_mul_of_one_le_left (a := (n : ℚ≥0)) (b := s) zero_le (Nat.one_le_cast.2 NeZero.one_le))) (l k)
    obtain ⟨c, z⟩ := h (s • coord k ·) a (Pi.single k s) (fun i => by ext1 l; by_cases l = k <;> simp [deg_coord, *]) l
      fun i j => ⟨![i, j] k, smul_coord_le.2 (by fin_cases k <;> simpa [pure, coord] using small)⟩
    simpa [diff_eq, mul_left_comm] using (M.abs_alt_le c).trans z.le

def Exact (W : ℕ) (N : Y.forms.Mod C) : Prop := ∀ ⦃r⦄ {y : Fin r → Y.B} {a d}, r ≤ W → (∀ k, y k ∈ Y.sec d) → (∀ k s, Commute (y k) s) →
  a + r • d ≤ (W + W * W : ℕ) → (∀ i j, ∃ k e, y k = Y.mono e ∧ e.deg = d ∧ e ≤ pure W i j) → N.homology (fun j => a + j • d) y = 0

theorem pure_mono (l : a ≤ b) (i j : Fin n) : pure a i j ≤ pure b i j := pure_le.2 ((pure_le.1 le_rfl).imp (l 0).trans (l 1).trans)

theorem within {j D j' D' : ℕ} (p : a ≤ W) (q : j ≤ j') (r : D ≤ D') : a + j • (D : Weight) ≤ (W + j' * D' : ℕ) := fun k => by
  have : a k ≤ W := p k
  simp; gcongr

theorem Exact.regular [NeZero n] (h : Exact W N) (nW : n ≤ W) : ∃ χ, Regular W N χ := by
  refine (exists_polynomial N id nW fun y a d e l all => ?_).imp fun _ k => ⟨fun D y p q mem comm all a l =>
    h p mem comm (within l p q) fun i j => (all i j).imp fun k e => ⟨_, e, deg_pure .., pure_mono (cast_le q) i j⟩, k _⟩
  have mem k : Y.mono (y k) ∈ Y.sec d := e k ▸ Y.mono_sec _
  exact ⟨isChain_of (A := Y.forms) mem (fun _ => Y.mono_comm _) a,
    h nW mem (fun _ => Y.mono_comm _) (l.trans (cast_le le_self_add)) fun i j => (all i j).imp fun k l => ⟨_, rfl, e k, l⟩⟩

structure Pieces (W W' : ℕ) (U : Chow n) (K : ℝ) {T : Steps Y.forms} (X : T.Chain N) (L : ℕ) where
  D : LenCat ℚ
  M : Y.forms.Mod D
  P : ℕ → Y.forms.Mod D
  μ : Chow n →ₗ[ℝ] ℝ
  ν : ℕ → Chow n →ₗ[ℝ] ℝ
  top : Regular W M μ
  regular (j) : Regular W (P j) (ν j)
  sum {χ : Chow n →ₗ[ℝ] ℝ} : Regular W' N χ → ∀ r, χ (U * r) = μ r + ∑ j ∈ range L, ν j r
  ann_top : ann N ≤ ann M
  ann_le (j) : ann N ≤ ann (P j)
  kills (j) : T.I j (j + 1) ≤ ann (P j)
  coker {a b d : Weight} {s : Y.B} {c : ℝ} : s ∈ Y.sec d → a + d = b → b ≤ W →
    (∀ l ≤ W', len (X.Q 0 (b + l)) - rank (N.act (a + l) (b + l) s ≫ X.π 0 _) ≤ c) → len (M.obj b) - rank (M.act a b s) ≤ K * c

theorem exists_pieces (n W B : ℕ) [NeZero n] (nW : n ≤ W) : ∃ W' U K, IsUnit U ∧ 0 ≤ K ∧ ∀ {Y : Scheme n} {C : LenCat ℚ} {N : Y.forms.Mod C}
    {T : Steps Y.forms} (X : T.Chain N) L, (∀ i j, Tame (T.I i j) B) → (∀ a, Mono (X.π L a)) → Segre W' N → Nonempty (Pieces W W' U K X L) := by
  obtain ⟨V⟩ : Nonempty (Words (Fin n × Fin n) (n + 1)) := inferInstance
  obtain ⟨w, K, c, pos, one, round⟩ := exists_rounding V.two
  obtain ⟨W₁, e₁⟩ : ∃ W₁, W₁ = W + W * W := ⟨_, rfl⟩
  obtain ⟨h, eh⟩ : ∃ h, h = W₁ + B := ⟨_, rfl⟩
  obtain ⟨H, eH⟩ : ∃ H, H = n * h + h := ⟨_, rfl⟩
  have hH : (n + 1) • (h : Weight) = H := by simp [eH, add_mul]
  refine ⟨V.r + H + w * H, ∑ l ∈ range w, c l • ch n (signed (l • (H : Weight))), K * w, isUnit_sum one _, by positivity,
    fun {Y C N T} X L tame mono reg => ?_⟩
  let p (a : Fin n × Fin n) := pure h a.1 a.2
  have deg k : (V.word p k).deg = H := (V.deg (fun _ => deg_pure ..) k).trans hH
  let E : T.Net V.r := {
    W := W₁, H := H, x k := Y.mono (V.word p k), le := cast_le (by omega), mem k := deg k ▸ Y.mono_sec _, comm _ := Y.mono_comm _
    generates {i j d} l s m := by
      have big : (B : Weight) + n • (h : Weight) ≤ d := le_of_add_le_add_left (le_trans (by rw [eH, eh]; simp only [nsmul_eq_mul]; exact le_of_eq (by push_cast; ring)) l)
      have sub d : low (T.I i j) B d ≤ T.I i j d := fun s m => low_map .id m fun e c t _ m h => h ▸ T.mul_mem (T.back le_rfl (Y.mono_sec e)) m
      simpa only [zero_smul, add_zero] using mem_multiples.1 (V.generates (p := p) (fun l => T.I i j (d + l • (h : Weight))) (fun l => by
        rw [succ_nsmul, ← add_assoc]
        exact ((tame i j).generates (le_add_right big)).trans (iSup_mono fun _ => Submodule.map_mono (sub _))) (hH.symm ▸ m)) }
  have ray {a l} (u : a ≤ E.W) (v : l ≤ w) : N.homology (fun j => a + l • E.H + j • E.H) E.x = 0 :=
    reg H E.x (by omega) (by omega) E.mem E.comm (fun i j => (V.onto fun _ => (i, j)).imp fun k e => congrArg Y.mono (by
      simp only [Words.word, e, p, sum_const, card_fin, ← hH, pure, smul_add, Pi.smul_apply, smul_assoc])) _
      ((within (u.trans E.le) v le_rfl).trans (cast_le (by omega)))
  have onto : E.Onto N w := fun a u l v o => (epi_iff_rank _).2 <| (rank_le_tgt _).antisymm <| by
    have := N.len_le_rank (isChain_of E.mem E.comm (a + (l + 1 - V.r) • E.H)); have two := V.two
    rwa [ray u (by omega), add_zero, add_assoc, add_assoc, ← add_smul, ← add_smul, Nat.sub_add_cancel o, show l + 1 - V.r + (V.r - 1) = l by omega] at this
  obtain ⟨R⟩ := round E.levels (E.mod X)
  have net o : Exact W (step R o) := fun m y a d _ mem comm l gen => by
    rw [← e₁] at l
    refine R.regular (γ := fun j => (o, a + j • d)) (isNet_of comm (fun k j p => E.mem_of_hom ((isChain_of (A := Y.forms) mem comm a).mem k p)) fun i => ?_)
    obtain ⟨k, e, u, rfl, le⟩ := gen (V.σ i 0).1 (V.σ i 0).2
    obtain ⟨f, v : V.word p i = _⟩ := exists_add_of_le ((le.trans (pure_mono (cast_le (W := W) (W' := h) (by omega)) _ _)).trans
      (single_le_sum (f := fun j => p (V.σ i j)) (fun _ _ => zero_le) (mem_univ 0)))
    refine ⟨k, Y.mono f, by rw [u, RingHom.id_apply, ← Y.mono_add, ← v], fun j lt => (E.sec_eq ?_ (.inl (le_trans ?_ l))).ge (T.back le_rfl (Y.mono_sec f))⟩
    · simp only [E, ← deg i, v, deg_add]; module
    · dsimp only; gcongr; exact lt
  have le : (W : Weight) ≤ E.W := cast_le (by omega)
  choose χ hχ using fun o => (net o).regular nW
  have segre o : Segre W _ := (hχ o).segre
  have euler o a := (hχ o).len (a := a)
  have short j {a} (l : a ≤ E.W) : len ((piece R j).obj a) = len ((step R (j + 1)).obj a) - len ((step R j).obj a) := by
    have := epi_down R onto j l; rw [piece, Mod.len_kernel, rank_of_epi]
  have kills j : ann N ≤ ann (step R j) := fun d s m => ⟨m.1, step_kills R j m.1 m.2⟩
  refine ⟨R.D, step R 0, piece R, χ 0, fun j => χ (j + 1) - χ j, hχ 0,
    fun j => ⟨fun D y p q mem comm all a l => ?_, fun l => by rw [short j (l.trans le), euler _ _ l, euler _ _ l]; rfl⟩, fun {ψ} eq r => ?_, kills 0,
    fun j d s m => ⟨m.1, fun a => Mod.act_eq_zero_of_mono (M := kernel _) (kernel.ι (down R j)) (Forms.mem_hom m.1) ((kills _ d m).2 a)⟩,
    fun j d s m => ⟨T.le m, (piece_kills R j · d s m)⟩, fun {a b d s t} m e l k => ?_⟩
  · have ch := isChain_of (A := Y.forms) mem comm a
    refine (Mod.homology_nonneg _ ch).antisymm' ((Mod.homology_short ch (kernel.condition (down R j))).1.trans_eq ?_)
    rw [segre _ D y p q mem comm all a l, segre _ D y p q mem comm all a l, zero_add, zero_add]
    refine sum_eq_zero fun I _ => ?_
    have := epi_down R onto j ((within l ((card_finset_fin_le I).trans p) q).trans (cast_le e₁.ge))
    rw [shortError, rank_of_mono, Mod.len_kernel, rank_of_epi]; ring
  · suffices ψ ∘ₗ .mulLeft ℝ _ = χ L from congr($this r).trans (by simp [-sum_sub_distrib, sum_range_sub (χ · r)])
    ext1 r; rw [apply_eq (χ L), apply_eq (_ ∘ₗ _)]; congr! 2 with a
    have l := le_trans (node_le a) (cast_le nW)
    have := len_step R pos.le mono (node a)
    simp only [add_smul, ← add_assoc] at this
    rw [sum_eq_zero fun j m => ray (l.trans le) (mem_range.1 m).le, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
    rw [← euler L _ l, this, LinearMap.comp_apply, LinearMap.mulLeft_apply, sum_mul, map_sum]; congr! 1 with j m
    rw [eq.len ((within ((l.trans le).trans E.le) (mem_range.1 m).le le_rfl).trans (cast_le (by omega))),
      map_add, AddChar.map_add_eq_mul, smul_mul_assoc, map_smul, mul_comm]; rfl
  · refine (coker_le R onto (E.mem_of_hom (i := 0) (j := 0) (Forms.mem_hom m e)) (le_self_add.trans (e.trans_le (l.trans le))) (l.trans le)).trans ?_
    rw [mul_assoc]; gcongr; refine (sum_le_card_nsmul _ _ t fun j m => ?_).trans (by simp)
    rw [show j • E.H = (j * H : ℕ) by simp [E]]; exact k _ (le_add_left (by gcongr; exact (mem_range.1 m).le))

end SteinbergForms.Lifting.Toric
