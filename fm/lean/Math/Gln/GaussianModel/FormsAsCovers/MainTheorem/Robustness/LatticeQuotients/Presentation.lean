import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Defs

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks Topology Submodule FormsAsCovers.Summit.Robustness.Bridge
open Grand.Variety (Consts)
open QuaternionForms (consts)
open scoped ENNReal NNReal Grand.Volume

theorem exists_values {R Λ : Type} [Blur.Sections R] [Ring Λ] {A : Ambient R Λ} {t U} (le : U ≤ A.Γ t) (holds : ∀ x : consts R, A.Holds U x) : ∃ V : A.Values t, V.ker = U := by
  let W := U.comap (A.Γ t).subtype
  refine ⟨⟨A.Γ t ⧸ W, .mk' ⟨⟨fun a => W.mapQ W ((A.whole t).const a) fun ξ => holds a ξ.1, ?_⟩, fun a b => ?_⟩ fun a b => ?_, W.mkQ, W.mkQ_surjective, fun _ _ => rfl⟩,
    (congrArg _ W.ker_mkQ).trans ((map_comap_subtype ..).trans (inf_of_le_right le))⟩ <;> refine W.linearMap_qext (LinearMap.ext fun ξ => ?_)
  exacts [congrArg (W.mkQ <| · ξ) (map_one (A.whole t).const), congrArg (W.mkQ <| · ξ) (map_mul (A.whole t).const a b), congrArg (W.mkQ <| · ξ) (map_add (A.whole t).const a b)]

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} {P : Type} [Divisors P] {d N k l l' : ℕ}
  {X : Summit.Model P d} [Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {T u w t : ℚ} {m : ℝ≥0} {η : ℝ} {𝓓 : Finset ℚ}

theorem Scene.len_rows (E : Scene c X N far) {M A : E.I × ℕ → Type} [∀ q, AddCommGroup (M q)] [∀ q, Module (E.R q) (M q)] [∀ q, Module (E.S q.1).Φ (M q)]
    [∀ q, SMulCommClass (E.S q.1).Φ (E.R q) (M q)] [∀ q, AddCommGroup (A q)] [∀ q, Module (E.R q) (A q)] (τ : ∀ q, Times (E.F q.1).whole (E.R q) (M q) (A q))
    (y : ∀ q (φ : (E.S q.1).Φ) ξ, (τ q).y φ ξ = φ • ξ) {V b} {U : E.β → ∀ q, Submodule (E.R q) (M q)}
    (steady : IsSteady (S := (E.F · |>.whole)) (E.F · |>.gens) τ E.T (fractions E.S E.𝓔) V (U b)) (carried : Carried E.𝒮 U) (wide : far → RowsNearlyInterchanged E.T E.𝒯 (placed V) U) (t : ℚ) :
    E.T.len (fun q => ⨆ a, lattice (S := (E.F · |>.whole)) (E.F · |>.gens) τ V (U a) ((E.ρ q).deg (degree E.ω E.base t b q - E.base a q)) q) (fun _ => ⊥) ≤
      .ofReal 1 * E.T.len (U b) (fun _ => ⊥) * .ofReal (max (t : ℝ) 0 ^ (2 * frank n - 2)) := by
  by_cases near : far
  · exact E.wide near E.T τ rfl y (wide near) t b steady.finite
  have rows := E.rows t
  simp only [near, Bool.cond_false] at rows
  obtain ⟨_, convex, rank, split⟩ := rows
  exact steady.len_le E.nested (fun i => ⟨convex i, E.reach near ..⟩) (by simpa using rank) fun a => (split a b).mono fun q h =>
    ⟨_, fun _ k => carried.takes (E.F q.1) _ (y q) k.1 k.2.1 k.2.2, h⟩

namespace Input
variable (D : Input E T m) {Y : Scheme c.R k l} (slow : Y.IsSlow c T u w η) (s : Scheme.Size k l l' 𝓓)

theorem lim_mono {U W : E.β → ∀ q, Submodule (E.R q) (D.V q)} {b} (le : ∀ q, U b q ≤ W b q) : D.lim U b ≤ D.lim W b :=
  map_mono (by simpa [E.T.G.le_closure_iff] using E.T.len_of_le le)

theorem holds {V b} {U : E.β → _} (based : IsBased E.k E.S E.T E.𝓔 (placed V) (U b)) (le : ∀ q, U b q ≤ D.row t b q) (a : consts c.R) :
    Lies (TestsBoundedBy.even '' V)ᶜ a.1 → (D.ambient b).Holds (D.lim U b) a :=
  based.holds E.free.holds (D.lattices b) le (D.based t b).1 (D.each t b) E.nested E.slopes E.const E.free.dense a

theorem holds_all {b} {U : E.β → _} (based : IsBased E.k E.S E.T E.𝓔 ∅ (U b)) (le : ∀ q, U b q ≤ D.row t b q) (a : consts c.R) : (D.ambient b).Holds (D.lim U b) a :=
  D.holds (V := ∅) (based.mono bot_le) le a ((OpField.lies _).mono (by simp))

theorem rel_based (t b) : IsBased E.k E.S E.T E.𝓔 (placed sharedSites) (D.Rel t b) :=
  (D.based t b).2.2.mono (by unfold placed; gcongr; rintro _ ⟨_, ⟨s, -, rfl⟩, rfl⟩; exact ⟨s, rfl⟩)

abbrev nil (t : ℚ) (b q) := D.Z true t b q ⊓ D.Z false t b q

theorem nil_based (t b) : IsBased E.k E.S E.T E.𝓔 ∅ (D.nil t b) := ((D.based t b).2.1 true).inf_comap (g := fun _ => .id) (fun _ _ _ _ => rfl) ((D.based t b).2.1 false)

theorem nil_le (t b q) : D.nil t b q ≤ D.row t b q := inf_le_left.trans ((D.le t b q).1 _)

theorem has_values (t b) : ∃ V : (D.ambient b).Values t, V.ker = D.lim (D.nil t) b := exists_values (D.lim_mono (W := D.row t) (D.nil_le t b)) (D.holds_all (D.nil_based t b) (D.nil_le t b))

abbrev input (b : E.β) : Y.Input (D.ambient b) T where
  toValues := (D.has_values Y.ω b).choose
  Z j t := D.lim (D.Z j t) b
  Rel t := D.lim (D.Rel t) b
  le j := (D.thick j b).le
  holds j t := D.holds_all ((D.based t b).2.1 j) fun q => (D.le t b q).1 j
  shut t a off := D.holds (D.rel_based t b) (D.le t b · |>.2) a (unshared_eq ▸ off)
  ker_le j := (D.has_values Y.ω b).choose_spec.trans_le (D.lim_mono fun _ => j.rec inf_le_right inf_le_left)
  mem i := (slow.mem i).1
  den := slow.den
  few := slow.few.2

abbrev whole (b : E.β) := (((D.ambient b).whole Y.ω).joint ((D.input slow b).line <| s.index ·)).side false

structure Built where
  C (b) : Realises (S := (E.F · |>.whole)) E.clock (E.F · |>.gens) (fractions E.S E.𝓔) D.times E.T (D.whole slow s b) (D.input slow b).map.ker
  carried (i) : Carried E.𝒮 (C · |>.U i)
  made (i) : Formed E.S {U | ∃ t, U = D.row t ∨ U = D.Rel t ∨ ∃ j, U = D.Z j t} _ (C · |>.U i)
  based (i b) : IsBased E.k E.S E.T E.𝓔 (placed sharedSites) ((C b).U i)
  eq (b) : (C b).W = D.row Y.ω b ∧ (C b).nil = D.nil Y.ω b ∧ (C b).V = sharedSites ∧ ∀ ξ, (D.lattices b).action.far ((C b).ι ξ) = ξ.1
  gens (i) : s.index i = .gens → Formed E.S (.range D.row) _ (C · |>.U (some i))
  free : Formed E.S (.range D.row) _ (C · |>.U none)

instance : Nonempty E.β := ⟨E.index 0⟩

set_option maxHeartbeats 800000 in
theorem gens_isTrue (r : ℕ) : IsTrue E.k E.𝓔 D.lattices E.𝒮 (.range D.row) Y.ω fun b => ((D.input slow b).line (𝓓 := 𝓓) .gens).U.map (.pi (padded (.proj ·) : Fin r → _)) :=
  have row (t) : IsPart E.k E.𝓔 D.lattices E.𝒮 (.range D.row) t (D.lim (D.row t)) :=
    (D.carried t).1.isTrue (by exact ⟨t, rfl⟩) (fun b => (D.based t b).1.mono bot_le) fun _ _ => le_rfl
  line_isTrue E.free.holds (fun b t => (D.based t b).1) (D.carried · |>.1) (𝒯 := .range D.row) (⟨·, rfl⟩) (𝓓 := ∅) (τ := T)
    (fun b => { D.input slow b with
      Z := fun _ t => D.lim (D.row t) b
      le := fun _ => le_rfl
      holds := fun _ t => D.holds_all (D.based t b).1 fun _ => le_rfl
      ker_le := fun j => ((D.input slow b).ker_le j).trans ((D.input slow b).le j _) }) (fun _ => row) (by simp) (slow.mem · |>.2) (by simp) .gens r

set_option maxHeartbeats 1600000 in
instance : Nonempty (D.Built slow s) := by
  let 𝒯 := {U | ∃ t, U = D.row t ∨ U = D.Rel t ∨ ∃ j, U = D.Z j t}
  have more {Ω U} (h : Formed E.S (.range D.row) Ω U) : Formed E.S 𝒯 Ω U := by
    induction h with
    | pi Ω m => exact .pi Ω (m.imp fun _ => (.inl ·.symm))
    | sup _ _ a b => exact a.sup b
    | inf _ _ a b => exact a.inf b
    | map z _ a => exact a.map z
    | inf_comap z _ _ a b => exact a.inf_comap z b
  have true (i) : ∃ U, (Carried E.𝒮 U ∧ Formed E.S 𝒯 _ U ∧ (s.index i = .gens → Formed E.S (.range D.row) _ U)) ∧
      ∀ b, Stands E.k (D.lattices b) E.𝓔 sharedSites Y.ω (U b) (((D.input slow b).line (s.index i)).U.map (.pi (padded (.proj ·) : Fin (s.K + 1) → _))) := by
    by_cases e : s.index i = .gens
    · rw [e]; exact (D.gens_isTrue slow _).imp fun _ => .imp_left <| .imp_right fun h => ⟨more h, fun _ => h⟩
    exact (line_isTrue E.free.holds (fun b t => (D.based t b).1) (D.carried · |>.1) (𝒯 := 𝒯) (⟨·, .inl rfl⟩) (D.input slow)
      (fun j t => ((D.carried t).2.1 j).isTrue (by exact ⟨t, .inr (.inr ⟨j, rfl⟩)⟩) (fun b => ((D.based t b).2.1 j).mono bot_le) fun b q => (D.le t b q).1 j)
      (fun t _ => (D.carried t).2.2.isTrue (by exact ⟨t, .inr (.inl rfl)⟩) (D.rel_based t) (D.le t · · |>.2)) (slow.mem · |>.2)
      (fun t _ i => sub_add t Y.ω Y.w ▸ (slow.lifts t i).2) _ _).imp fun _ => .imp_left <| .imp_right (⟨·, (absurd · e)⟩)
  choose U u stands using true
  have key (b) := have ker := (D.has_values Y.ω b).choose_spec
    exists_realises E.free.holds (L := D.lattices b) (V := sharedSites) E.F E.slopes E.const (D.based Y.ω b).1 (D.each Y.ω b) (D.nil_based Y.ω b) (D.nil_le Y.ω b)
      (fun a m => Eq.subst (motive := ((D.ambient b).Holds · a)) ker ((D.input slow b).holds_ker ⟨a, m⟩)) (D.whole slow s b) (.refl ..) (fun _ _ => rfl)
      (fun i => (stands i b).congr (.of_eq (Ambient.coeffs_whole ((D.input slow b).line <| s.index ·) i)))
      ((comap_map_eq_of_injective (Submodule.injective_subtype _) (D.input slow b).map.ker).symm.trans (congrArg _ ker))
  choose C x y z eq same using key
  refine ⟨C, fun i => ?_, fun i => ?_, fun i b => ?_, fun b => ⟨x b, y b, z b, same b⟩, fun i e => ?_, ?_⟩ <;> simp only [eq]
  exacts [i.rec (fun _ _ _ _ m l _ k i j => (D.carried Y.ω).1 m l _ (k i j)) (u · |>.1), i.rec (.pi _ (U := D.row Y.ω) ⟨_, .inl rfl⟩) (u · |>.2.1),
    i.rec (((D.based Y.ω b).1.mono bot_le).pi _) (stands · b |>.1), (u i).2.2 e, .pi _ (U := D.row Y.ω) ⟨_, rfl⟩]

theorem finite_prod (t b q g) : E.T.ℓ q ((D.times q).prod (E.F q.1).gens ∅ (D.row t b q) ((E.ρ q).deg g)) ⊥ ≠ ∞ := by
  by_cases near : far; exact D.bounded near t b q g
  obtain ⟨A, convex, le⟩ := E.bounded q g
  obtain ⟨B, mem, bases⟩ := E.slopes.bases q.1 convex (E.reach near ..) one_pos
  have key := (E.F q.1).plain.prod_le_of_bases (E.T.ℓ q) (T := ∅) (Z := D.row t b q) (Z' := spreadOff E.S ∅ B q (D.row t b q)) ⟨.refl _, by simp⟩
    (fun a _ => (OpField.lies a).mono (by simp)) (D.times q).mul bases (E.slopes.copy _ B) le_rfl (D.times q).mul_y (fun a _ ξ m => by
      refine (mem_comap (f := DistribSMul.toLinearMap (E.R q) _ (Variety.emb E.k (E.S q.1).Φ a))).1 (span_le.2 ?_ m)
      rintro _ ⟨φ, w, -, ξ, m, rfl⟩; exact subset_span ⟨_, (E.F q.1).plain.wide a w, (OpField.lies _).mono (by simp), ξ, m, mul_smul ..⟩)
    fun φ w _ ξ m => subset_span ⟨φ, w, (OpField.lies _).mono (by simp), ξ, m, rfl⟩
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (E.slopes.finite q.1 convex) (QuaternionForms.Rk.mono_left
    ((span_mono (Set.image2_subset_left (E.F q.1).plain.subset_seed)).trans (QuaternionForms.Rk.le_closure _))), ENNReal.ofReal_ne_top⟩) (D.finite _ b q B mem))
      (((E.T.ℓ q).mono_left (span_le.2 ?_)).trans key)
  rintro _ ⟨s, a, -, u, m, ξ, i, rfl⟩
  obtain ⟨z, mem, rfl⟩ := Model.Over.IsCleared.sections_le_of_le le a
  exact mem_iSup_of_mem _ (mem_iSup_of_mem ⟨_, Diagonal.PartialClassEmbedding.fn_mem mem, u, m, ((E.F q.1).eq _ u).symm⟩ ⟨ξ, i, rfl⟩)

variable {D} in
theorem Sheet.finite (S : D.Sheet) (q src) : ((S.carrier q).lat src).IsFinite := fun g => by
  rw [← E.gauge]
  refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun b _ => ?_) ((E.T.ℓ q).iSup_le_sum ..)
  refine ne_top_of_le_ne_top ?_ ((E.T.ℓ q).mono ((D.times q).prod_le_pi (S.le b src q)) (pi_univ_bot.trans_le bot_le))
  rw [(E.T.ℓ q).pi]; exact ENNReal.sum_ne_top.2 fun _ _ => D.finite_prod _ b q _

namespace Built
variable {D slow s} (B : D.Built slow s)

abbrev sheet : D.Sheet := ⟨Y.ω, s.K + 1, (B.C · |>.U), fun b r q => (((B.C b).le q).2 r).trans (pi_mono fun _ _ => (congrFun (B.eq b).1 q).le), (B.C · |>.nil),
  fun b => congrFun (B.eq b).2.1⟩

theorem rows : AreRows E.Q 1 B.C E.ρ E.ω E.base := by
  have nil : (B.C · |>.nil) = D.nil Y.ω := funext (B.eq · |>.2.1)
  refine ⟨E.le, E.smul, fun t b => E.len_rows D.times (fun _ _ _ => rfl) (U := (B.C · |>.nil)) (B.C b).steady.2.1 ?_ (fun h => ?_) t, fun r t b =>
    E.len_rows (D.times · |>.pi _) (fun _ _ _ => rfl) (U := (B.C · |>.U r)) ((B.C b).steady.2.2 r) (B.carried r) (fun h => ?_) t⟩
  · rw [nil]; exact fun _ _ _ _ m l ξ => .imp ((D.carried _).2.1 _ m l ξ) ((D.carried _).2.1 _ m l ξ)
  · rw [nil]; exact ((D.reached h _ _).2.1 true).inf_comap (g := fun _ => .id) (fun _ _ _ _ => rfl) ((D.reached h _ _).2.1 false)
  rw [(B.eq b).2.2.1]
  refine (B.made r).conveyed ?_
  rintro _ ⟨t, rfl | rfl | ⟨j, rfl⟩⟩
  exacts [(D.reached h t _).1, (D.reached h t ∅).2.2, (D.reached h t _).2.1 j]

theorem len {F} (gen : E.terms.Good (Formal.gen F)) (rel : E.terms.Good F.rel) (j t b) :
    gap E.T.𝒰 (B.sheet.top F t b) (B.sheet.bot F t b) = .ofReal ((F.map E.terms.limit).len (((D.input slow b).present s).side j) E.T.G t) := by
  classical
  have := B.rows.carriers_formal_lengths E.free E.nested (fun _ => rfl) (B.eq · |>.2.2.1) ((D.input slow b).onto_whole _ j) rfl gen rel t
  rw [one_mul] at this
  rw [gap_eq E.gauge]; exact this

variable (D slow s) in
abbrev total := Scheme.Input.sum (fun b : E.window => D.input slow b) (E.index 0)

theorem finite (b) : E.T.G (⊤ : Submodule _ (D.input slow b).W) ⊥ ≠ ∞ := by
  refine ne_top_of_le_ne_top ((D.lattices b).finite Y.ω) ?_
  rw [← (D.input slow b).down_top, ← show (D.input slow b).down ⊥ = ⊥ by simp [Ambient.Values.down]]
  exact ((D.input slow b).len_le le_rfl bot_le).trans (((Same.of_eq rfl).eq (D.lattices b).action.sub_bot).trans_le ((D.lattices b).action.len_sub_le ..))

theorem len_total {F : Formal c.R (s.K + 1)} (rows : Rows (F.gen ∪ F.rel)) (j t) :
    ENNReal.ofReal (F.len (((total D slow).present s).side j) E.T.G t) = ∑ b : E.window, .ofReal (F.len (((D.input slow b).present s).side j) E.T.G t) := by
  classical exact (Scheme.Input.isSum (E.index 0) (fun b : E.window => D.input slow b) s j).len (fun b => finite b.1) rows t

set_option maxHeartbeats 800000 in
theorem hasFormalLengths_presentation (j) : HasFormalLengths E.terms E.T.𝒰 B.sheet.carrier E.ω (fun b : E.window => E.base b) (((total D slow).present s).side j) E.T.G where
  finite := B.sheet.finite
  len F gen rel t := (len_total (F := F.map E.terms.limit) (rows_union.2 ⟨gen.rows, rel.rows⟩) j t).trans (Finset.sum_congr rfl fun b _ => (B.len (F := F) gen rel j t b.1).symm)
  nil good t b := by
    classical
    have := B.rows.nil E.free E.nested (fun _ => rfl) (V := sharedSites) good t b.1
    rw [gap_eq E.gauge]; exact this
end Built
end Input
end FormsAsCovers.Summit.Robustness.Middle
