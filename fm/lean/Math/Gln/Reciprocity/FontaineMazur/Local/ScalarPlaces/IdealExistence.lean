import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.PresentationProduct

noncomputable section

open MetricLattice

namespace FontaineMazurTheory.Local.NewPlaces

open Bundle IndexRelabelling Move Source

variable {Λ : DepthSpace} {G : Ground Λ} {S T : G.Sub} {e e₀ : Embedding G.toBundle G.toBundle}

variable (G) in
structure Exact extends Source G where
  full : toSource.Full
  same : toSource.beyond toSource = 0

namespace Exact

theorem eq_zero {P : Source G} {R : Exact G} (h : P.beyond R.1 ≤ 0) : P.beyond R.1 = 0 := h.antisymm (R.full.beyond_nonneg P)

theorem beyond_trans {P : Source G} {Q R : Exact G} (h : P.beyond Q.1 = 0) (k : Q.1.beyond R.1 = 0) : P.beyond R.1 = 0 :=
  eq_zero (by linarith [P.beyond_triangle Q.full R.full])

instance : Preorder (Exact G) where
  le P Q := P.1.beyond Q.1 = 0
  le_refl := same
  le_trans _ _ _ := beyond_trans

theorem le_def {P Q : Exact G} : P ≤ Q ↔ P.1.beyond Q.1 = 0 := .rfl

theorem loss_anti {P Q : Exact G} (h : P ≤ Q) (hS : S.FinDeg) : Q.loss S ≤ P.loss S := by
  linarith [loss_le P.full Q.full hS, le_def.1 h]

def ofSum {U P Q : Source G} (full : U.Full) (sum : U.IsSum P Q) (h : P.beyond U ≤ 0) (k : Q.beyond U ≤ 0) : Exact G :=
  ⟨U, full, le_antisymm (by linarith [(sum.beyond_le full).2.2]) (full.beyond_nonneg U)⟩

theorem sum_le_iff {U : Exact G} {P Q : Source G} (sum : U.IsSum P Q) (R : Exact G) : U ≤ R ↔ P.beyond R.1 = 0 ∧ Q.beyond R.1 = 0 := by
  obtain ⟨a, b, c⟩ := sum.beyond_le R.full
  exact ⟨fun h => ⟨eq_zero (a.trans_eq h), eq_zero (b.trans_eq h)⟩, fun h => eq_zero (by linarith [h.1, h.2])⟩

variable (P Q R : Exact G)

theorem exists_sup : ∃ U : Exact G, U.IsSum P.1 Q.1 ∧ U.length = Q.length - P.1.beyond Q.1 := by
  obtain ⟨U, full, sum, len, -⟩ := exists_sum (P.meet Q.1) (X := P.fst Q.1) (X' := P.snd Q.1) (full_mono (Q.full.widen ..) le_sup_right)
  have ne := (mul_pos P.unit_pos Q.unit_pos).ne'
  rw [missing_fst_snd, unit_meet, mul_div_cancel_left₀ _ ne] at len
  replace sum : U.IsSum P.1 Q.1 := by
    obtain ⟨A, A', hA, hA', eq, apart, h⟩ := sum
    refine ⟨A, A', hA, hA', eq, apart, fun R hR => ⟨(h R hR).1.trans ?_, (h R hR).2.trans ?_⟩⟩ <;>
      change _ / (P.meet Q.1).unit = _
    · rw [lossMod_fst, unit_meet, mul_div_cancel_left₀ _ ne]
    · rw [lossMod_snd, unit_meet, mul_div_cancel_left₀ _ ne]
  obtain ⟨a, -, c⟩ := sum.beyond_le Q.full
  have := Q.1.beyond_add_length U
  refine ⟨ofSum full sum ?_ (by linarith [Q.same]), sum, len.antisymm (by linarith [full.beyond_nonneg Q.1, Q.same])⟩
  linarith [(sum.beyond_le P.full).2.2, P.same, P.1.beyond_add_length U, P.1.beyond_add_length Q.1]

theorem meet_le : (P.meet Q.1).beyond P.1 = 0 ∧ (P.meet Q.1).beyond Q.1 = 0 :=
  ⟨eq_zero ((meet_beyond_le _ _ P.full).1.trans_eq P.same), eq_zero ((meet_beyond_le _ _ Q.full).2.trans_eq Q.same)⟩

def inf : Exact G := ⟨P.meet Q.1, P.full.meet Q.full, le_antisymm
  (by linarith [beyond_meet_le P.full Q.full (P.full.meet Q.full), (meet_le P Q).1, (meet_le P Q).2]) ((P.full.meet Q.full).beyond_nonneg _)⟩

theorem le_inf_iff : R ≤ inf P Q ↔ R ≤ P ∧ R ≤ Q :=
  ⟨fun h => ⟨beyond_trans h (meet_le P Q).1, beyond_trans h (meet_le P Q).2⟩, fun h =>
    eq_zero ((beyond_meet_le P.full Q.full R.full).trans (by linarith [le_def.1 h.1, le_def.1 h.2]))⟩

theorem length_inf : (inf P Q).length = P.length + P.1.beyond Q.1 := (length_meet_le P.full Q.full).antisymm <| by
  linarith [P.1.beyond_triangle (P.full.meet Q.full) Q.full, (meet_le P Q).1, (meet_le P Q).2, P.1.beyond_add_length (P.meet Q.1)]

theorem beyond_whole (P : Source G) : P.beyond ⟨⊥, ⊤, .bot, .top⟩ = 0 := by simp [P.beyond_eq _ even_ne_odd, length, widen]

variable (G) in
def top : Exact G := ⟨⟨⊥, ⊤, .bot, .top⟩, sup_top_eq _, beyond_whole _⟩

theorem part_above_beyond (P : Source G) {R : Source G} (hR : R.Full) (hS : S.FinDeg) : (P.part (P.above S)).beyond R = R.loss S := by
  rw [← part_left_beyond P R hS, beyond, (hR.isLoss_mod P.kernel).sup_eq (hR.lossMod_kernel le_rfl) (missing_left_right _ hS P.finDeg_kernel)]
  rfl

theorem exists_add (hS : S.FinDeg) : ∃ U : Exact G, U.length = P.length - P.loss S ∧ ∀ R : Exact G, U ≤ R ↔ P ≤ R ∧ R.loss S = 0 := by
  obtain ⟨U, full, sum : U.IsSum _ P.1, len, -, zero⟩ := exists_sum P.1 (X := P.above S) (X' := P.space) (full_mono P.full le_sup_right)
  rw [missing_above, mul_div_cancel_left₀ _ P.unit_pos.ne'] at len
  obtain ⟨a, -, c⟩ := sum.beyond_le P.full
  rw [part_above_beyond _ P.full hS] at a c
  have := P.1.beyond_add_length U
  refine ⟨ofSum full sum ((part_above_beyond _ full hS).trans (zero hS (.inl rfl))).le (by linarith [P.same]),
    len.antisymm (by linarith [full.beyond_nonneg P.1, P.same]), fun R => (sum_le_iff (by exact sum) R).trans ?_⟩
  rw [part_above_beyond _ R.full hS, and_comm]; rfl

theorem exists_span (hS : S.FinDeg) (hT : T.FinDeg) (span : S ⊔ T = ⊤) : ∃ U : Exact G, U.loss S = 0 ∧ U.loss T = 0 ∧ U.length = missing S T := by
  obtain ⟨U, full, sum, len, ge, zero⟩ := exists_sum (top G).1 (X := G.tensor.left S) (X' := G.tensor.left T) (by rw [← map_sup, span, map_top])
  have a := zero hS (by simp [top])
  have b := zero hT (by simp [top])
  refine ⟨ofSum full sum ((part_left_beyond _ _ hS).trans a).le ((part_left_beyond _ _ hT).trans b).le, a, b,
    (len.trans ?_).antisymm ((ge rfl).trans' ?_)⟩ <;> simp [top, unit, G.left_eq, missing_sub _ hS hT]

abbrev map (v : Visible e₀ e) (P : Exact G) : Exact G := ⟨P.1.map e, P.full.map v, (beyond_map v ..).trans P.same⟩

abbrev mul : Exact G := ⟨P.1.mul Q.1, P.full.mul Q.full, mul_beyond P.full Q.full P.same Q.same⟩

theorem sum_mul_le {U P P' : Exact G} (sum : U.IsSum P.1 P'.1) (h : P.mul Q ≤ R) (k : P'.mul Q ≤ R) : U.mul Q ≤ R := by
  obtain ⟨A, A', hA, hA', eq, apart, same⟩ := sum
  have a := beyond_trans (Q := P.mul Q) (mul_beyond P.full Q.full ((same _ P.full).1.trans P.same) Q.same) h
  have b := beyond_trans (Q := P'.mul Q) (mul_beyond P'.full Q.full ((same _ P'.full).2.trans P'.same) Q.same) k
  refine eq_zero (le_trans (le_of_eq ?_) ((part_sup_beyond_le (U.1.mul Q.1) R.full ((U.part A).mul Q.1).finDeg ((U.part A').mul Q.1).finDeg
    (by rw [missing_inf_right _ hA hA' Q.finDeg, apart, mul_zero])).trans (add_nonpos a.le b.le)))
  refine congrArg (beyond · R.1) (Source.ext rfl ?_)
  exact (congrArg (fun V : Source G => (V.mul Q.1).space) eq).trans (Tensor.left_sup_inf_right ..)

theorem loss_space (le : P.map (.rename even) ≤ R) (zero : R.loss (G.tensor.right P.kernel) = 0) : R.loss P.space = 0 := by
  let V := P.part ((G.rename (both even (.refl ℕ))).sub P.space ⊔ G.tensor.left (G.tensor.right P.kernel))
  have full : V.Full := by rw [Full, ← sup_assoc, (P.map (.rename even)).full, top_sup_eq]
  have apart : missing ((G.rename (both even (.refl ℕ))).sub P.space) (G.tensor.left (G.tensor.right P.kernel)) = 0 := by
    simpa [G.left_eq, G.right_eq, G.rename_rename_sub] using missing_left_right (G.tensorOn (both even (.refl ℕ)) (odd.trans even) fun m n => by
      simp only [both_apply, Function.Embedding.trans_apply, even_apply, odd_apply]; split_ifs <;> omega) P.finDeg P.finDeg_kernel
  have below : V.beyond R.1 ≤ 0 := (part_sup_beyond_le P.1 R.full (by finite_degree) (by finite_degree) apart).trans
    (add_nonpos (Eq.le le) ((part_left_beyond _ _ (by finite_degree)).trans zero).le)
  have inside : V.loss P.space = P.lossMod P.kernel P.space := by
    obtain ⟨j, l, r⟩ : ∃ j : ℕ ↪ ℕ, even.trans j = both (.refl ℕ) even ∧ odd.trans j = odd.trans odd :=
      ⟨join _ _ fun m n => by simp only [both_apply, Function.Embedding.trans_apply, even_apply, odd_apply]; split_ifs <;> omega,
        even_trans_join .., odd_trans_join ..⟩
    have b : (both even (.refl ℕ)).trans j = both (.refl ℕ) odd := natEmbedding_ext_even_odd
      (by rw [← trans_assoc, even_trans_both, trans_assoc, l]; simp) (by rw [← trans_assoc]; simpa using r)
    have space : (G.rename j).sub V.space = widen odd even P.space P.kernel := by
      simp [V, widen, G.left_eq, G.right_eq, G.rename_rename_sub, b, trans_assoc, l]
    rw [loss, lossIn, ← missing_sub (G.rename j) (by finite_degree) V.finDeg,
      ← missing_sub (S := _ ⊔ _) (G.rename j) (by finite_degree) V.finDeg, space]
    simp only [lossMod, lossIn, spare_left, spare_right, map_sup, G.left_eq, G.right_eq, G.rename_rename_sub, l, r, V]
  refine le_antisymm ?_ (R.full.isLoss.nonneg P.space)
  linarith [loss_le full R.full P.finDeg, (div_eq_zero_iff.1 P.same).resolve_right P.unit_pos.ne']

end Exact

variable (G) in
def Presented : Type := Antisymmetrization (Exact G) (· ≤ ·)

namespace Presented

def mk (P : Exact G) : Presented G := toAntisymmetrization _ P

theorem onto : Function.Surjective (mk (G := G)) := Quotient.mk_surjective

def lift₂ (F : Exact G → Exact G → Exact G) (h : ∀ {P P' Q Q'}, P ≤ P' → Q ≤ Q' → F P Q ≤ F P' Q') :
    Presented G → Presented G → Presented G := Quotient.map₂ F fun _ _ e _ _ e' => ⟨h e.1 e'.1, h e.2 e'.2⟩

theorem sup_le_iff' {P Q R : Exact G} : (P.exists_sup Q).choose ≤ R ↔ P ≤ R ∧ Q ≤ R := Exact.sum_le_iff (P.exists_sup Q).choose_spec.1 R

instance : Lattice (Presented G) where
  __ : PartialOrder (Presented G) := instPartialOrderAntisymmetrization
  sup := lift₂ (fun P Q => (P.exists_sup Q).choose) fun h k => sup_le_iff'.2 ((sup_le_iff'.1 le_rfl).imp h.trans k.trans)
  inf := lift₂ .inf fun h k => (Exact.le_inf_iff ..).2 (((Exact.le_inf_iff ..).1 le_rfl).imp h.trans' k.trans')
  le_sup_left := onto.forall₂.2 fun _ _ => (sup_le_iff'.1 le_rfl).1
  le_sup_right := onto.forall₂.2 fun _ _ => (sup_le_iff'.1 le_rfl).2
  sup_le := onto.forall₃.2 fun _ _ _ h k => sup_le_iff'.2 ⟨h, k⟩
  inf_le_left := onto.forall₂.2 fun P Q => (P.meet_le Q).1
  inf_le_right := onto.forall₂.2 fun P Q => (P.meet_le Q).2
  le_inf := onto.forall₃.2 fun _ _ _ h k => (Exact.le_inf_iff ..).2 ⟨h, k⟩

instance : OrderTop (Presented G) where
  top := mk (.top G)
  le_top := onto.forall.2 fun P => Exact.beyond_whole P.1

def loss (Y : Presented G) : G.Sub → ℝ := (onto Y).choose.loss

theorem loss_mk (P : Exact G) (h : S.FinDeg) : loss (mk P) S = P.loss S :=
  have eq := (onto (mk P)).choose_spec
  (Exact.loss_anti eq.ge h).antisymm (Exact.loss_anti eq.le h)

theorem isLoss (Y : Presented G) : IsLoss (loss Y) := (onto Y).choose.full.isLoss

theorem loss_mk_top (P : Exact G) : loss (mk P) ⊤ = P.length := (loss_mk P .top).trans P.loss_top

instance : MetricLattice (Presented G) :=
  letI : ValuedLattice (Presented G) := ⟨(-loss · ⊤), onto.forall₂.2 fun P Q => by
      change -loss (mk (P.exists_sup Q).choose) ⊤ + -loss (mk (P.inf Q)) ⊤ = _
      simp only [loss_mk_top, (P.exists_sup Q).choose_spec.2, P.length_inf]; ring,
    onto.forall₂.2 fun P Q lt => lt_of_not_ge fun h => lt.not_ge <| Exact.eq_zero <| by
      simp only [loss_mk_top] at h
      linarith [P.1.beyond_add_length Q.1, Exact.le_def.1 lt.le]⟩
  { dist Y Z := relVal Y Z + relVal Z Y
    dist_self _ := by simp [relVal]
    dist_comm _ _ := add_comm ..
    dist_triangle X Y Z := by linarith [relVal_triangle X Y Z, relVal_triangle Z Y X]
    eq_of_dist_eq_zero {Y Z} h := le_antisymm (relVal_nonpos_iff.1 (by linarith [relVal_nonneg Z Y]))
      (relVal_nonpos_iff.1 (by linarith [relVal_nonneg Y Z]))
    dist_eq Y Z := by rw [relVal_eq_val_sup_sub, relVal, inf_comm]; ring }

theorem val_mk (P : Exact G) : val (mk P) = -P.length := congrArg _ (loss_mk_top P)

theorem relVal_mk (P Q : Exact G) : relVal (mk P) (mk Q) = P.1.beyond Q.1 := by
  change val (mk P) - val (mk (P.inf Q)) = _
  rw [val_mk, val_mk, P.length_inf]; ring

theorem exists_add (S : G.Sub) (Y : Presented G) :
    ∃ U : Presented G, S.FinDeg → val U = val Y + loss Y S ∧ ∀ Z, U ≤ Z ↔ Y ≤ Z ∧ loss Z S = 0 := by
  by_cases h : S.FinDeg
  · obtain ⟨P, rfl⟩ := onto Y
    obtain ⟨U, len, le⟩ := P.exists_add h
    exact ⟨mk U, fun _ => ⟨by rw [val_mk, val_mk, loss_mk _ h, len]; ring, onto.forall.2 fun R => by rw [loss_mk _ h]; exact le R⟩⟩
  · exact ⟨Y, (absurd · h)⟩

def map (v : Visible e₀ e) : LatticeHom (Presented G) (Presented G) :=
  let F : Presented G → Presented G := Quotient.map (.map v) fun _ _ h => ⟨(beyond_map v ..).trans h.1, (beyond_map v ..).trans h.2⟩
  have value : ∀ Y, val (F Y) = val Y := onto.forall.2 fun P => (val_mk (P.map v)).trans (by rw [val_mk, length_map v])
  have rel : ∀ Y Z, relVal (F Y) (F Z) = relVal Y Z := onto.forall₂.2 fun P Q =>
    (relVal_mk (P.map v) (Q.map v)).trans (by rw [relVal_mk, beyond_map v])
  have mono : Monotone F := fun _ _ h => relVal_eq_zero_iff.1 ((rel ..).trans (relVal_eq_zero_iff.2 h))
  { toFun := F
    map_sup' Y Z := (eq_of_le_of_val_le (mono.le_map_sup Y Z) (by simpa [relVal_eq_val_sup_sub, value] using (rel Y Z).ge)).symm
    map_inf' Y Z := eq_of_le_of_val_le (mono.map_inf_le Y Z) (by have := rel Y Z; simp only [relVal, value] at this ⊢; linarith) }

theorem loss_map (v : Visible e₀ e) (h : S.FinDeg) : ∀ Y, loss (map v Y) (e₀.sub S) = loss Y S := onto.forall.2 fun P =>
  (loss_mk (P.map v) (e₀.finDeg_sub h)).trans (by rw [loss_mk _ h, Source.loss_map v _ h])

def mul : Presented G → Presented G → Presented G := lift₂ .mul fun {_ P _ Q} => mul_beyond P.full Q.full

theorem mul_mk (P Q : Exact G) : mul (mk P) (mk Q) = mk (P.mul Q) := rfl

theorem map_mk (v : Visible e₀ e) (P : Exact G) : map v (mk P) = mk (P.map v) := rfl

theorem sup_mul : ∀ Y Y' Z : Presented G, mul (Y ⊔ Y') Z = mul Y Z ⊔ mul Y' Z := onto.forall₃.2 fun P P' Q =>
  le_antisymm (Exact.sum_mul_le Q _ (P.exists_sup P').choose_spec.1 (sup_le_iff'.1 le_rfl).1 (sup_le_iff'.1 le_rfl).2)
    (sup_le (mul_beyond (Exact.full _) Q.full (sup_le_iff'.1 le_rfl).1 Q.same) (mul_beyond (Exact.full _) Q.full (sup_le_iff'.1 le_rfl).2 Q.same))

theorem mk_eq_of_hide {P Q : Exact G} (h : ℕ ↪ ℕ) (eq : Q.kernel = (G.rename h).sub P.kernel ∧ Q.space = (hide G h).sub P.space) : mk P = mk Q :=
  le_antisymm ((beyond_of_hide Q.1 h eq.1 eq.2).symm.trans Q.same) ((beyond_of_hide P.1 h eq.1 eq.2).trans P.same)

theorem mk_eq {P Q : Exact G} (ker : P.kernel = Q.kernel) (space : P.space = Q.space) : mk P = mk Q :=
  mk_eq_of_hide (.refl ℕ) (by simp [ker, space, hide, both_refl])

attribute [local simp] Ground.rename_rename_sub both_trans both_refl shuffle rename_perm pushPerm_pushPerm

theorem perm_both_odd (P : G.Perms) (g) (X : G.Sub) :
    (P.perm (pushPerm (even.trans even) g)).sub ((G.rename (both odd odd)).sub X) = (G.rename (both odd odd)).sub X := by
  have ne (m n) : (even.trans even) m ≠ both odd odd n := by rw [← even_trans_both even even]; exact both_ne_both _ _
  simpa [G.right_eq] using congrArg (G.rename (join _ _ ne)).sub (P.perm_right g X)

variable (G) in
def ideals : Ideals G where
  Lat := Presented G
  val_top := (val_mk _).trans (by simp [Exact.top, length])
  loss := loss
  add S Y := (exists_add S Y).choose
  val_add h Y := ((exists_add _ Y).choose_spec h).1
  add_le_iff h := ((exists_add _ _).choose_spec h).2 _
  loss_bot Y := (isLoss Y).bot
  loss_top _ := (neg_neg _).symm
  loss_mono hS hT le Y := (isLoss Y).mono le
  liouville hS hT Y := (isLoss Y).liouville hS hT
  exists_span {S T} hS hT span := by
    obtain ⟨U, a, b, len⟩ := Exact.exists_span hS hT span
    exact ⟨mk U, (loss_mk _ hS).trans a, (loss_mk _ hT).trans b, by rw [val_mk, len]⟩
  rename f := map (.rename f)
  rename_refl := onto.forall.2 fun P => mk_eq rfl (by simp)
  rename_rename f g := onto.forall.2 fun P => mk_eq rfl (by simp)
  loss_rename h f := loss_map (.rename f) h
  mul := mul
  sup_mul := sup_mul
  mul_top := onto.forall.2 fun P => (mk_eq_of_hide (P := P.map (.rename even)) (Q := P.mul (.top G)) even (by simp [Exact.top, joint])).symm
  mul_natural f g := onto.forall₂.2 fun P Q => mk_eq rfl (by simp)
  mul_comm := onto.forall₂.2 fun P Q => mk_eq_of_hide exchange (by simp [joint, sup_comm, inf_comm])
  mul_assoc {h} a b c := onto.forall₃.2 fun P Q R => mk_eq_of_hide h (by simp [joint, a, b, c, sup_assoc, inf_assoc])
  loss_mul_inf hS hT := onto.forall₂.2 fun P Q => by
    simp (disch := finite_degree) only [mul_mk, loss_mk]; exact (loss_mul P.full Q.full hS hT).1
  loss_mul_sup hS hT := onto.forall₂.2 fun P Q => by
    simp (disch := finite_degree) only [mul_mk, loss_mk]; exact (loss_mul P.full Q.full hS hT).2
  exists_perm A := ⟨fun g => map (.perm A g), onto.forall.2 fun P => mk_eq rfl (by simp [A.perm_one]),
    fun g k => onto.forall.2 fun P => mk_eq rfl (by simp [A.perm_mul]), fun f g => onto.forall.2 fun P => mk_eq rfl (by simp),
    fun g => onto.forall₂.2 fun P Q => mk_eq rfl (by simp [perm_both_odd]), fun h g => loss_map (.perm A g) h⟩
  exists_source := onto.forall.2 fun P ε pos => by
    have f := G.tensor.finDeg_right P.finDeg_kernel
    have ne := P.unit_pos
    refine ⟨P.kernel, P.space, P.summand, P.finDeg, (sup_comm ..).trans P.full, ?_, ?_⟩
    · have spec := (((exists_add _ (map (.rename even) (mk P))).choose_spec f).2 _).1 le_rfl
      obtain ⟨R, eq⟩ := onto (exists_add (G.tensor.right P.kernel) (map (.rename even) (mk P))).choose
      rw [← eq] at spec ⊢
      rw [loss_mk _ P.finDeg, P.loss_space R spec.1 ((loss_mk _ f).symm.trans spec.2)]
      exact (mul_pos pos ne).le
    · rw [val_mk, ← unit, ← div_le_iff₀ ne, missing_comm, ← length]; linarith

end Presented

theorem nonempty_ideals (G : Ground Λ) : Nonempty (Ideals G) := ⟨Presented.ideals G⟩

end FontaineMazurTheory.Local.NewPlaces
