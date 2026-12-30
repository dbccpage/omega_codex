import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.FirstAveraging.ComparableSheaves

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) c.square.R}
  {Φ Φ' : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R} {Λ : Type} [Ring Λ] {k : ℕ} {a T : ℚ} {G : Gauge Λ}

set_option maxHeartbeats 800000

variable (c) in
abbrev onY (s : c.R) : c.square.R := c.fst (moveHom evenSpareSiteEmbedding s)

theorem mirror_acts (h : IsDirect c.Q c.mem true ν τ 𝓢 Φ) (h' : IsDirect c.Q c.mem false ν τ 𝓢 Φ') {μ : ScaledLengthModel c.M.X} (maps' : 𝓢.Maps μ.𝓡 Prod.fst Φ') {κ : ℚ × ℚ → (consts c.M.X.Lim)ˣ}
    (e : ∀ ⦃a b f⦄, f ∈ 𝓢.sec (b - a) → (κ b).1 * μ.π a.2 b.2 (moveHom berth (Φ a b f)) = μ.π a.1 b.1 (moveHom evenSiteEmbedding (Φ' a b f)) * (κ a).1) {t t' s} (m : s ∈ μ.𝓡.sec (t' - t))
    (k : ∀ T, onY c s ∈ 𝓢.sec ((t', T) - (t, T))) (T U) :
    κ (t', U) * μ.π U U (ev (Φ (t, T) (t', T) (onY c s))) = μ.π t t' (ev s) * (κ (t, U) * μ.π U U (ev (Φ (t, T) (t, T) 1))) := by
  have one := e (𝓢.one_mem' (t, U)); have two := e (k U)
  rw [berth_direct h (𝓢.one_mem' _) (.of_fixed smul_one), h.shift (𝓢.one_mem' (t, U)) (𝓢.one_mem' (t, T)) rfl rfl] at one
  have x : moveHom berth (Φ (t, U) (t', U) (onY c s)) = ev (Φ (t, U) (t', U) (onY c s)) := by
    obtain ⟨_, -, lies⟩ := h.lies
    refine Mirror.move_congr (lies (k U) (c.fst.lies_iff.2 (QuaternionForms.lies_move evenSpareSiteEmbedding (Nominal.lies s)))) fun _ m => Layer.berth_eq ?_
    obtain ⟨_, ⟨v, -, rfl⟩, rfl⟩ | ⟨v, -, rfl⟩ := m <;> simp [evenSpareSiteEmbedding, relationSites]
  have y : Φ' (t, U) (t', U) (onY c s) = ev (moveHom evenSpareSiteEmbedding s) * Φ' (t, U) (t, U) 1 := h'.other (s := moveHom evenSpareSiteEmbedding s) (k U) rfl
  have z {R : Type} [Sections R] (s : R) : moveHom evenSiteEmbedding (ev (moveHom evenSpareSiteEmbedding s)) = ev s := by
    simp only [ev, QuaternionForms.moveHom_apply, Variety.move_move']; exact congrArg (move · s) (Function.Embedding.ext evenSiteEmbedding_even)
  rw [x, h.shift (k U) (k T) rfl rfl, y, map_mul, z] at two
  exact two.trans ((congrArg (· * _) (μ.is.isRep.mul (b := t) (μ.full.move even m) (μ.full.move evenSiteEmbedding (maps'.mem (𝓢.one_mem' (t, U)))))).trans
    ((mul_assoc ..).trans (congrArg _ one.symm)))

variable (c) in
def spell (Φ : ℚ × ℚ → ℚ × ℚ → c.square.R → c.R) (T : ℚ) (f : Formula c.R) (p : Letter c.R) : Set (Letter c.R) :=
  {⟨T, T, Φ (p.src, T) (p.tgt, T) (onY c p.val)⟩, ⟨T, T, Φ (p.tgt, T) (p.tgt, T) 1⟩, ⟨T, f.tgt, f.L⟩, ⟨f.src, f.tgt, f.E⟩}

theorem len_side {K : Type} [OpField K] {d} {X : Polarised K Unit d} (J : Joint X.Lim Λ k) (j) (P : Formal X.Lim k) (t) : P.len (J.side true) G t = P.len (J.side j) G t := rfl

theorem areAlike [NeZero k] {J : Joint c.R Λ k} {F F₂ δ N} {D : Bool → _} {E : Fin N → Set _} {φ : c.Direct} (links : J.MixesInside G a (c.Θ a) F φ.ν δ)
    (h : IsDirect c.Q c.mem false φ.ν φ.τ 𝓢 Φ) (count : 𝓢.all.Countable) (le : φ.𝓢.all ⊆ 𝓢.all) (has : ∀ j, HasRows c (J.side j) a 𝓢) (small : φ.ν * φ.τ ^ (2 * frank n - 2) < 1)
    (fin : G (⊤ : Submodule Λ J.W) ⊥ ≠ ∞) (pa : 0 ≤ a) (mT : T ∈ Icc 0 τ) (top : τ + a ≤ φ.τ) (sub : ∀ i, ∀ p ∈ E i, p ∈ φ.𝓢.all ∧ Lies (range Layer.spare)ᶜ p.2)
    (finite : F.Finite) (deg : ∀ p ∈ F, p.src ≤ τ ∧ p.tgt ≤ τ) (f : ℚ → Formula c.R) (secs : F₂ ⊆ (sections c.R).letters) (few : F₂.Finite)
    (low : ∀ p ∈ F₂, p.src ≤ φ.τ ∧ p.tgt ≤ φ.τ ∧ ∀ T, onY c p.val ∈ φ.𝓢.sec ((p.tgt, T) - (p.src, T))) (mem : ∀ p ∈ F₂, spell c φ.Φ T (f p.tgt) p ⊆ F)
    (near : ∀ p ∈ F₂, ∀ j, ∀ᶠ μ in largeModelsFilter c.M.X (τ + a), let N := inside (J.side j) a (c.Θ a) μ.π; let t := p.tgt
      G ((N.box φ.Φ).part (t, T) ⊓ ⨅ i, ((N.box φ.Φ).cut (E i)).bot (t, T)) ((f t).val N T) ≤ 0 ∧ miss G N φ.Φ E (f t) t T ≤ .ofReal (μ.ν * δ))
    (fits : ∀ j, Rows (D j)) (tiny : ∀ j, let C := (firstBlur c Φ (J.side j) a T E).rel; C ⊆ D j ∧ ∀ p ∈ F₂, (Formal.mk (Ω := Fin N) 0 (D j) C).len (J.side j) G p.tgt ≤ δ) :
    AreAlike (J.side true) G {Row.diag (Fin N) (seed k (onX c) Φ a (c.Θ a) T)} D F₂ φ.ν (8 * δ) := by
  obtain ⟨Ψ, is, same⟩ := φ.is.extend (Graded.le_iff.1 h.le) count
  replace is := is.mono (𝓢' := 𝓢) (Graded.le_closure fun _ m => .inl (.inr m))
  have pτ : 0 ≤ φ.τ := by linarith only [mT.1, mT.2, pa, top]
  replace links := eventually_mixes (τ := τ + a) links pa finite fun p m => (deg p m).imp (add_le_add · le_rfl) (add_le_add · le_rfl)
  obtain ⟨μ, ⟨links, near, rows, letters, old, maps, maps', mθ, mq⟩, eν, eτ⟩ := exists_of_eventually_largeModelsFilter (links.and <| (few.eventually_all.2 fun t m => eventually_all.2 (near t m)).and <|
    (eventually_all.2 fun j => (rows_union.2 ⟨(has j |>.seed h T).diag, fits j⟩).eventually_in_largeModelsFilter).and <| eventually_ring_of_large <| (few.eventually_all.2 fun _ m => Graded.eventually_mem (secs m)).and <|
      (large_maps φ.is (count.mono le)).and <| (large_maps is count).and <| (large_maps h count).and <|
      (Graded.eventually_mem (c.Θ_mem pa)).and <| eventually_all.2 fun j => eventually_all.2 fun r => eventually_all.2 fun i =>
        Graded.eventually_mem (𝓐 := sections c.R) (a := J.deg r) (J.mem j r i)) top φ.is.comes.pos pτ small
  obtain ⟨m, r, z, links⟩ := links eν
  have scalar := c.Θ_scalar a
  rw [← eν, ← eτ] at is h; rw [← eτ] at top low pτ
  obtain ⟨κ, l, -, e⟩ := exists_mirror is h count maps maps' Empty.elim nofun 0
  have sees (j) := (sees_of_mirror (T := T) is h (has j) (by linarith only [mT.2, top]) pτ maps mθ (mq j) l fun _ _ _ m _ => e m).restrict old le same
  refine ⟨μ, fun t => if t ≤ μ.τ then lifted (Fin N) J μ a T (c.Θ a) φ.Φ (fun t => κ (t, T + a)) (flatSpan (J.side true) (r T) (z T)) t else ⊥, eν, rows, fun t => ?_,
    fun p m => ⟨letters p m, (low p m).1, (low p m).2.1, ?_⟩⟩
  · dsimp only; split_ifs with l; swap
    · exact ⟨⟨Empty, inferInstance, nofun, nofun, (iSup_of_empty _).symm⟩, bot_le⟩
    refine ⟨.spread (.map _ (.map _ (.map _ ⟨Fin m, inferInstance, fun _ => some (r T), fun i _ => z T i, rfl⟩))), ?_⟩
    rw [spans_diag, (sees true).span_seed l]; exact Submodule.map_mono (Submodule.map_mono (Submodule.map_mono (Submodule.map_mono le_top)))
  obtain ⟨l₁, l₂, my⟩ := low p m
  have acts := mirror_acts is h maps' e (letters p m) (fun T => @le (_, _) (my T)) T (T + a)
  rw [same _ _ _ (my T), same _ _ _ (φ.𝓢.one_mem' (p.src, T))] at acts
  have k (q) (i : q ∈ spell c φ.Φ T (f p.tgt) p) := links q (mem p m i)
  obtain ⟨x, y, z⟩ := joined (G := G) (p := p) (D := D) (E := E) (f := f p.tgt) (δ := .ofReal (μ.ν * δ)) (Rel := fun t => flatSpan (J.side true) (r t) (z t)) sees
    (scalar.odd_eq_self.trans scalar.ev_eq.symm) l₁ l₂ sub (my T) acts ⟨(k _ (.inr (.inr (.inl rfl)))).1, (k _ (.inr (.inr (.inr rfl)))).1⟩ (fun q i => (k q i).2)
    (near p m) fun j => ⟨(tiny j).1, by
      have := Formal.gauge_eq (M := J.side true) (P := .mk (Ω := Fin N) 0 (D j) (firstBlur c Φ (J.side j) a T E).rel) (t := p.tgt) fin
        ((fits j).1.countable.mono (union_subset subset_rfl (tiny j).1)) μ (fun x i => rows j x (.inr (union_subset subset_rfl (tiny j).1 i))) ((sub_zero _).trans_le l₂)
      dsimp only at this; rw [sub_zero] at this
      exact this.trans_le (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((len_side J j ..).trans_le ((tiny j).2 p m)) μ.pos.le))⟩
  rw [← eν, mul_left_comm, ENNReal.ofReal_mul (by simp), ENNReal.ofReal_ofNat]
  constructor <;> simp only [l₁, l₂, ↓reduceIte] <;> assumption

end FormsAsCovers.Summit.Robustness.Second
