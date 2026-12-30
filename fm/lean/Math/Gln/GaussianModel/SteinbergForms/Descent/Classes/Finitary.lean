import Gln.GaussianModel.SteinbergForms.Descent.Classes.GramMatrices
import Gln.GaussianModel.SteinbergForms.Descent.Shadows.CoinSubspaceClasses
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts

noncomputable section

namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois Maass Filter Set Equiv
open RankTwoForms (finitary)

variable {Ω K : Lin} [Tensor Ω] [Tensor K] {ι α : Type} [Finite ι] {𝒰 : Ultrafilter ℕ} {B : Set Site}

def Merges (X : K.Sub ι) : Prop := ∀ s : Set Site, s.Finite → ∀ ε > 0,
  ∃ (Θ : K.Sub (Unit ⊕ Unit)) (Y : K.Sub ι), IsPacking Θ ∧ On sᶜ Θ ∧ finitary Y ∧ dist (turn Θ X) Y < ε

theorem closure_finitary_map (i : SitedFieldEmbedding Ω K) {X : Ω.Sub ι} (h : finitary.closure X) : finitary.closure (i X) :=
  map_mem_closure i.continuous h fun _ => .imp fun _ => .imp_right i.on

theorem closure_finitary_of_part {k : SubField K} (p : RankTwoForms.IsPart k) {X : K.Sub ι} (x : k X) : finitary.closure X := by
  obtain ⟨I, _, s, _, A, f, rfl⟩ := p
  let C : SubField K := ⟨finitary.closure, finitary.closed_closure, fun g _ h => map_mem_closure (perm g).continuous h fun _ ⟨_, f, o⟩ => ⟨_, f.image g, On.image o g⟩⟩
  exact (SubField.gen_le.2 fun i => subset_closure (s := {X | finitary X}) (f i) : .gen A ≤ C) x

theorem exists_termwise (𝒰 : Ultrafilter ℕ) (φ : ℕ → Emb K K) :
    ∃ σ : Emb (FieldUltrapower 𝒰 K) (FieldUltrapower 𝒰 K), ∀ {ι : Type} [Finite ι] (X : ℕ → K.Sub ι), σ (ulim 𝒰 X) = ulim 𝒰 fun n => φ n (X n) := by
  have (ι : Type) [Finite ι] (Y : (FieldUltrapower 𝒰 K).Sub ι) : ∃ Z, ∀ X : ℕ → K.Sub ι, ulim 𝒰 X = Y → Z = ulim 𝒰 fun n => φ n (X n) := by
    obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
    exact ⟨ulim 𝒰 fun n => φ n (Y n), fun X e => by simpa only [ultralimit_eq_iff, Emb.dist_eq] using e.symm⟩
  choose f e using this
  replace e ι [Finite ι] X := e ι _ X rfl
  refine ⟨⟨.mk' (f _) (fun X Y => ?_) (fun m X => ?_) fun m X => ?_, fun X => ?_⟩, e _⟩ <;> obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  · obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y; rw [← ultralimit_inf, e, e, e]; simp
  · rw [← ultralimit_map₂, e, e]; simp
  · rw [← ultralimit_comap, e, e]; simp
  exact (congrArg rk (e _ X)).trans (tendsto_nhds_unique (tendsto_rk_ultralimit 𝒰 _) (by simpa using tendsto_rk_ultralimit 𝒰 X))

theorem exists_merge [Complete K] (le : (𝒰 : Filter ℕ) ≤ atTop) (b : B.Countable) {κ : ℕ → Type} [∀ k, Finite (κ k)] {Y : ∀ k, ℕ → K.Sub (κ k)}
    (m : ∀ n, Merges (.sigma fun k : Fin n => Y k n)) : ∃ (T : Set Site) (σ : Emb (FieldUltrapower 𝒰 K) (FieldUltrapower 𝒰 K)) (Z : ∀ k, ℕ → K.Sub (κ k)),
      T.Countable ∧ Disjoint T B ∧ (∀ k n, finitary (Z k n)) ∧ (∀ k, σ (ulim 𝒰 (Y k)) = ulim 𝒰 (Z k)) ∧
      (∀ {ι : Type} [Finite ι] {X : (FieldUltrapower 𝒰 K).Sub ι} {V}, On V X → On Tᶜ X → On (T ∪ V) (σ X)) ∧ (∀ X : (FieldUltrapower 𝒰 K).Sub Unit, On (B ∪ T)ᶜ X → σ X = X) ∧
        ∀ {ι : Type} [Finite ι] {A : K.Sub ι}, finitary.closure A → On Tᶜ A → σ (udiag 𝒰 K A) = udiag 𝒰 K A := by
  classical
  obtain ⟨f, sub⟩ := countable_iff_exists_subset_range.1 b
  choose Θ Z pack off fin near using fun n : ℕ => m n (f '' Iio n) ((finite_Iio n).image f) (1 / (n + 1)) (by positivity)
  choose S away s on using fun n => On.exists_countable (off n)
  obtain ⟨τ, far⟩ := Site.exists_disjoint b (b.union (countable_iUnion s))
  choose g go stay using fun n => show ∃ g : Perm Site, (∀ x ∈ S n ∩ B, g x = τ x) ∧ ∀ x ∉ S n ∩ B, x ∉ τ '' B → g x = x by
    let e : ↥(S n ∩ B) ⊕ ↥(S n ∩ B) ↪ Site := ⟨_, Subtype.val_injective.sumElim (τ.injective.comp Subtype.val_injective) fun x y => far.ne_of_mem (.inl x.2.2) ⟨y, y.2.2, rfl⟩⟩
    refine ⟨Perm.viaEmbedding (.sumComm _ _) e, fun x m => Perm.viaEmbedding_apply _ e (.inl ⟨x, m⟩), fun x p q => Perm.viaEmbedding_apply_of_notMem _ _ _ ?_⟩
    rintro ⟨y | y, rfl⟩; exacts [p y.2, q ⟨y, y.2.2, rfl⟩]
  let T := (⋃ n, S n) \ B ∪ τ '' B
  have t : T.Countable := ((countable_iUnion s).mono sdiff_subset).union (b.image τ)
  obtain ⟨σ, lim⟩ : ∃ σ : Emb (FieldUltrapower 𝒰 K) (FieldUltrapower 𝒰 K), ∀ {ι : Type} [Finite ι] (X : ℕ → K.Sub ι), σ (ulim 𝒰 X) = ulim 𝒰 fun n => perm (g n) (turn (Θ n) (X n)) := by
    simpa only [Emb.comp_apply, turnEmb_apply] using exists_termwise 𝒰 fun n => (perm (g n)).comp (turnEmb (pack n))
  have fix {ι : Type} [Finite ι] {X : K.Sub ι} {n} (a : On (S n)ᶜ X) (o : On Tᶜ X) : perm (g n) (turn (Θ n) X) = X := by
    rw [← turnEmb_apply (pack n), turnEmb_of_indep _ (Indep.symm ⟨_, on n, a⟩)]
    exact On.fixed (On.inter a o) fun x m => stay n x (m.1 ·.1) (m.2 <| .inr ·)
  have st n : S n ⊆ B ∪ T := fun x m => (em _).imp_right fun c => .inl ⟨mem_iUnion_of_mem n m, c⟩
  refine ⟨T, σ, fun k n => if l : k < n then perm (g n) ((Z n).map (.pull (⟨⟨k, l⟩, ·⟩))) else ⊤, t, disjoint_sdiff_left.union_left (far.mono_left subset_union_left).symm,
    fun k n => by dsimp only; split; exacts [let ⟨_, f, o⟩ := fin n; ⟨_, f.image _, On.image (Class.map _ o) _⟩, Class.top _],
    fun k => (lim _).trans (eq_of_forall_dist_le fun ε p => dist_ultralimit_le ?_), fun v k => ?_, fun X k => ?_, fun {ι _ A} a o => eq_of_forall_dist_le fun ε p => ?_⟩
  · filter_upwards [le (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const p), le (eventually_gt_atTop k)] with n l (lt : k < n)
    have : Y k n = (Lin.Sub.sigma fun k : Fin n => Y k n).map (.pull (⟨⟨k, lt⟩, ·⟩)) := le_antisymm
      (fun x m => ⟨fun p => Pi.single (M := fun k => κ k → K.M) k x p.1 p.2, Lin.Sub.mem_sigma.2 fun i => by
        obtain rfl | c := eq_or_ne i.1 k; exacts [by simpa, by simp [c]], by simp⟩) (Lin.Sub.map_le_iff.2 fun x m => by simpa using Lin.Sub.mem_sigma.1 m ⟨k, lt⟩)
    rw [dite_eq_left lt, Emb.dist_eq, this, ← turnEmb_apply (pack n), Hom.map_map, turnEmb_apply]; exact (dist_map_le ..).trans ((near n).le.trans l)
  · obtain ⟨X, _, o, rfl⟩ := exists_ultralimit_on (On.inter v k)
    refine lim X ▸ on_ultralimit (.of_forall fun n => On.mono (On.image (Class.turn_mem _ (On.inl (on n)) (On.inr (o n))) _) (image_subset_iff.2 fun x m => ?_))
    rw [mem_preimage]; by_cases c : x ∈ S n ∩ B; exact .inl (.inr ⟨x, c.2, (go n x c).symm⟩)
    rw [stay n x c (m.elim (fun m => disjoint_left.1 far (.inr (mem_iUnion_of_mem n m))) fun m k => m.2 (.inr k))]
    exact m.imp (fun m => (st n m).resolve_left (c ⟨m, ·⟩)) (·.1)
  · obtain ⟨X, _, o, rfl⟩ := exists_ultralimit_on k
    exact (lim X).trans (congrArg _ (funext fun n => fix (On.mono (o n) (compl_subset_compl.2 (st n))) (On.mono (o n) (compl_subset_compl.2 subset_union_right))))
  obtain ⟨X, ⟨V, v, x⟩, l⟩ := Metric.mem_closure_iff.1 a _ (half_pos p)
  obtain ⟨U, k, u, o⟩ := On.exists_countable o
  obtain ⟨h, e, d⟩ := exists_perm_disjoint u v.countable t (disjoint_compl_right.mono_right k)
  have same : σ (udiag 𝒰 K (perm h X)) = udiag 𝒰 K (perm h X) := by
    rw [← ulim_const_eq_ultrapowerDiagonal, lim]; refine ultralimit_congr₄ (le ?_)
    have : ∀ᶠ n in atTop, ∀ y ∈ h '' V, y ∉ S n := (v.image h).eventually_all.2 fun y m => by
      by_cases c : y ∈ B; swap; exact .of_forall fun n k => (st n k).elim c (disjoint_right.1 d m)
      obtain ⟨i, rfl⟩ := sub c; exact (eventually_gt_atTop i).mono fun n l k => away n k ⟨i, l, rfl⟩
    exact this.mono fun n k => fix (On.mono (On.image x h) k) (On.compl (On.image x h) d)
  rw [← (perm h).dist_eq, On.fixed o e] at l
  grw [dist_triangle_right _ _ (σ (udiag 𝒰 K (perm h X)))]; rw [σ.dist_eq, same, Emb.dist_eq]; linarith

variable [Complete Ω] [IsRich Ω] [Complete K] [IsRich K] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {K₀ : Lin} [Tensor K₀]
  [Complete K₀] [IsRich K₀] {j₀ : PartialFieldEmb F.const K₀} {j : PartialFieldEmb F.const K} {i : SitedFieldEmbedding K₀ K} {e : G → ℝ} {v : ℝ}

variable (j) in
structure HasTerms (y : Cyc (FieldUltrapower 𝒰 K) F) (Y : ℕ → K.Sub Unit) : Prop where
  ultralimitEqRel : ulim 𝒰 Y = y.rel
  finite (n) : finitary (Y n)
  descends : ∃ (d : ℕ → ℕ) (W : ∀ k, ℕ → K.Sub (Fin (d k))) (v : ℝ), (∀ k n, finitary (W k n)) ∧
    ∀ {N E : Lin} [Tensor N] [Complete N] [Tensor E] [Complete E] [IsRich E] (τ : SitedFieldEmbedding K N) (i : SitedFieldEmbedding E N) {j' : PartialFieldEmb F.const E} {Y' : ℕ → E.Sub Unit},
      Agrees j' i (τ.compPartialFieldEmb j) → (∀ k n, i.range (τ (W k n))) → (∀ n, i (Y' n) = τ (Y n)) → (y.at' (ulim 𝒰 Y')).IsBundle ((udiag 𝒰 E).compPartialFieldEmb j') v

theorem HasTerms.map {y : Cyc (FieldUltrapower 𝒰 K₀) F} {Y} (h : y.HasTerms j₀ Y) (a : Agrees j₀ i j) : (y.map (i.upow 𝒰)).HasTerms j (i <| Y ·) :=
  let ⟨d, W, v, f, k⟩ := h.descends
  ⟨by simp [← h.ultralimitEqRel], fun n => (h.finite n).imp fun _ => .imp_right i.on, d, (i <| W · ·), v, fun k n => (f k n).imp fun _ => .imp_right i.on,
    fun τ s _ _ b => k (τ.comp i) s fun _ _ _ c => (b c).trans (congrArg (τ ·) (a c).symm)⟩

theorem Agrees.upow (a : Agrees j₀ i j) (𝒰 : Ultrafilter ℕ) : Agrees ((udiag 𝒰 K₀).compPartialFieldEmb j₀) (i.upow 𝒰) ((udiag 𝒰 K).compPartialFieldEmb j) := fun _ _ _ c => by simp [a c]

variable (le : (𝒰 : Filter ℕ) ≤ atTop) (part : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : Ω.Sub ι⦄, F.const A → finitary.closure (j A)) (agrees : Agrees j₀ i j)
  (m : ∀ ⦃ι : Type⦄ [Finite ι] (X : K₀.Sub ι), Merges (i X))
include le part agrees m

theorem IsBundle.exists_finitary {y : Cyc (FieldUltrapower 𝒰 K₀) F} (b : y.IsBundle ((udiag 𝒰 K₀).compPartialFieldEmb j₀) v) :
    ∃ Z : ℕ → K.Sub Unit, (y.at' (ulim 𝒰 Z)).HasTerms j Z ∧ (y.at' (ulim 𝒰 Z)).IsBundle ((udiag 𝒰 K).compPartialFieldEmb j) (size G Unit v) ∧ ∀ e z w,
      z.IsBundle ((udiag 𝒰 K).compPartialFieldEmb j) w → pair ((udiag 𝒰 K).compPartialFieldEmb j) e (y.at' (ulim 𝒰 Z)) z = pair ((udiag 𝒰 K).compPartialFieldEmb j) e (y.map (i.upow 𝒰)) z := by
  obtain ⟨p, h⟩ := exists_marks b.eventually
  replace b := b.map (agrees.upow 𝒰)
  obtain ⟨U, u, valid⟩ := b.exists_valid
  obtain ⟨B, c, sub, on, off⟩ : ∃ B : Set Site, B.Countable ∧ U ⊆ B ∧ (∀ k, On B (p k).sub) ∧ ∀ k, (p k).off ⊆ B := by
    choose V v o using fun k => exists_on (p k).sub
    exact ⟨_, u.union (countable_iUnion fun k => (v k).union (p k).countable), subset_union_left, fun k => On.mono (o k) fun _ m => .inr (mem_iUnion_of_mem k (.inl m)),
      fun k _ m => .inr (mem_iUnion_of_mem k (.inr m))⟩
  replace valid := valid.mono sub
  choose X _ eq using fun k => exists_ultralimit_eq (y.rel.prod (p k).sub)
  obtain ⟨T, σ, Z, t, d, fin, lim, lies, far, fix⟩ := exists_merge le c (Y := (i <| X · ·)) fun n => by simpa using m (.sigma fun k : Fin n => X k n)
  let φ := σ.comp (i.upow 𝒰).toEmb
  replace lim k {κ : Type} [Finite κ] (f : Mat κ _) {A} (e : (y.rel.prod (p k).sub).comap f = A) : (ulim 𝒰 fun n => (Z k n).comap f) = φ A := by
    simp [φ, ← e, ← eq, ← lim]
  have rel := lim 0 .inl (A := y.rel) (by ext; simp)
  have keeps k : On (p k).offᶜ (φ (p k).sub) ∧ ∀ A, F.const A → udiag 𝒰 K₀ (j₀ A) = (p k).sub → φ (p k).sub = udiag 𝒰 K (j A) :=
    have o := (i.upow 𝒰).on (On.compl (on k) d)
    ⟨On.mono (lies ((i.upow 𝒰).on (p k).on) o) (union_subset (d.mono_right (off k)).subset_compl_right le_rfl), fun A a e => by
      have : i.upow 𝒰 (p k).sub = udiag 𝒰 K (j A) := e ▸ agrees.upow 𝒰 a
      rw [Emb.comp_apply, this]; exact fix (part a) ((udiag 𝒰 K).on_iff.1 (this ▸ o))⟩
  obtain ⟨R⟩ : Nonempty (F.Over ((udiag 𝒰 K).compPartialFieldEmb j)) := inferInstance
  refine ⟨fun n => (Z 0 n).comap .inl, ⟨rfl, fun n => Class.comap _ (fin 0 n), _, fun k n => (Z k n).comap .inr, size G Unit v, fun k n => Class.comap _ (fin k n),
    fun {N E} _ _ _ _ _ τ s j' Y a w e => ?_⟩, ?_⟩
  · obtain ⟨R⟩ : Nonempty (F.Over ((udiag 𝒰 E).compPartialFieldEmb j')) := inferInstance
    let ψ := (τ.upow 𝒰).toEmb.comp φ
    let ρ := (s.upow 𝒰).invOn.toPartialRankEmbedding.comp (ψ.toPartialRankEmbedding ((s.upow 𝒰).range.toClass.preimage ψ.toHom)) fun _ _ _ => id
    have val {κ : Type} [Finite κ] {A : (FieldUltrapower 𝒰 K₀).Sub κ} {A'} (e : s.upow 𝒰 A' = τ.upow 𝒰 (φ A)) : ρ A = A' := show (s.upow 𝒰).invOn (τ.upow 𝒰 (φ A)) = _ by simp [← e]
    rw [← val (A := y.rel) (A' := ulim 𝒰 Y) (by simp only [← rel, SitedFieldEmbedding.uprod_ultralimit, e])]
    refine ⟨R, h ⟨R, ρ⟩ fun k => ?_⟩
    choose W e using fun n => s.range_apply.1 (w k n)
    replace e : s.upow 𝒰 (ulim 𝒰 W) = τ.upow 𝒰 (φ (p k).sub) := by simp only [← lim k .inr (A := (p k).sub) (by ext; simp), SitedFieldEmbedding.uprod_ultralimit, e]
    exact ⟨(SitedFieldEmbedding.range_apply _).2 ⟨_, e⟩, (val e).symm ▸ (s.upow 𝒰).on_iff.1 (e ▸ (τ.upow 𝒰).on (keeps k).1), fun A c e => val (by rw [(keeps k).2 A c e]; simp [a c])⟩
  rw [rel]
  have b' : ((y.map (i.upow 𝒰)).at' (σ (y.map (i.upow 𝒰)).rel)).IsBundle ((udiag 𝒰 K).compPartialFieldEmb j) (size G Unit v) := ⟨R, h ⟨R, φ.toPartialRankEmbedding ⊤⟩ fun k => ⟨trivial, keeps k⟩⟩
  rw [show y.at' (φ y.rel) = (y.map (i.upow 𝒰)).at' (σ (y.map (i.upow 𝒰)).rel) from rfl]
  generalize y.map (i.upow 𝒰) = y at b b' valid
  refine ⟨b', fun e z w k => ?_⟩
  obtain ⟨w, b, b', k⟩ := (((eventually_ge_atTop _).mono fun _ => b.mono).and (((eventually_ge_atTop _).mono fun _ => b'.mono).and
    ((eventually_ge_atTop _).mono fun _ => k.mono))).exists
  obtain ⟨s, V, v, apart, q⟩ := k.exists_apart (c.union t)
  rw [← pair_move (z := z) s, ← pair_move (z := z) s, pair_eq_integral b' (k.move s) R, pair_eq_integral b (k.move s) R]; congr! 4 with g
  refine poly_ext F (width G w) ((c.union t).union v) fun M wide => ?_
  have out : Disjoint T (B ∪ V ∪ M.sites) := (d.union_right (apart.mono_left subset_union_right)).union_right (wide.off.mono_left fun _ m => .inl (.inr m))
  rw [← b.number_eq (k.move s) R (valid.mono subset_union_left) q apart wide,
    ← b'.number_eq (k.move s) R ((valid.mono subset_union_left).at' (union_comm .. ▸ lies valid.on (On.compl valid.on d))) q apart wide,
    ← valid.number_map q (j := (udiag 𝒰 K).compPartialFieldEmb j) (j' := (udiag 𝒰 K).compPartialFieldEmb j) ⟨σ.toPartialRankEmbedding _, fun a o => fix (part a) (j.on a (On.compl o out)),
      fun o w => On.mono (lies w (On.compl o out)) (union_subset_union_left _ out.subset_compl_right)⟩
      (b.root wide fun _ m => .inl (.inl m)) (k.root wide subset_union_right) le_rfl]
  congr 1; exact Cyc.ext rfl rfl (far _ (On.compl q.on apart)).symm

theorem Bundles.exists_finitary {y : α → Cyc (FieldUltrapower 𝒰 K₀) F} (b : Bundles ((udiag 𝒰 K₀).compPartialFieldEmb j₀) y) (symm : ∀ g, e g⁻¹ = e g) :
    ∃ z : α → Cyc (FieldUltrapower 𝒰 K) F, (∀ a, (z a).cell = (y a).cell ∧ ∃ Z, (z a).HasTerms j Z) ∧
      Bundles ((udiag 𝒰 K).compPartialFieldEmb j) z ∧ gram ((udiag 𝒰 K).compPartialFieldEmb j) e z z = gram ((udiag 𝒰 K₀).compPartialFieldEmb j₀) e y y := by
  rw [← b.gram_map b (agrees.upow 𝒰)]
  choose v b using b
  choose Z fin c h using fun a => (b a).exists_finitary le part agrees m
  exact ⟨fun a => (y a).at' _, fun a => ⟨rfl, _, fin a⟩, fun a => ⟨_, c a⟩, Matrix.ext fun a a' =>
    (h a e _ _ (c a')).trans ((pair_comm symm).trans ((h a' e _ _ ((b a).map (agrees.upow 𝒰))).trans (pair_comm symm)))⟩

end SteinbergForms.Cyc
