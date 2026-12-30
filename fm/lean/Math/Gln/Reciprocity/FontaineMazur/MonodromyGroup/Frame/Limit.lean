import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.RandomBranchesSample
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.Exchangeability
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.FamiliesAtInfinity
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Joining.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Frame

open CatZeroCone EuclideanCone CompleteMetricLattice
open scoped RealInnerProductSpace NNReal

open Function

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {A : ℝ → G.Sub}

theorem indep_of_exchangeable {F S} (h : Exchangeable P 𝓠 A F S) (o : ℕ) (I J : Set ℕ) :
    ∀ W ∈ span F (insert o I) J, ∀ W' ∈ span F (insert o Iᶜ) Jᶜ, val (W ⊓ W') = val W * val W' := by
  rintro _ ⟨Φ, hΦ, rfl⟩ _ ⟨Ψ, hΨ, rfl⟩
  have ex (Φ : Word (ℕ × ℕ × ℝ)) := h.val_eq Φ id (V := fun _ => F) (o := o) (fun _ => .inl rfl) rfl
  have letter {u : Set (ℕ ⊕ ℕ)} (a : ℕ × ℕ × ℝ) (k : (a.1 = o ∨ .inl a.1 ∈ u) ∧ .inr a.2.1 ∈ u) :
      G.IsSupportedOnFactors u (branchLetter (update (fun _ => F) o fun v => G.tensor.right (A v)) id a) := by
    by_cases same : a.1 = o
    · simpa only [branchLetter, same, update_self, place_right] using G.on_copy k.2 _
    · exact on_place (k.1.resolve_left same) k.2 _
  rw [ex Φ, ex Ψ]
  exact (ex (.inf Φ Ψ)).trans ((on_eval (u := Sum.inl '' I ∪ Sum.inr '' J) Φ fun a ha => letter a (by simpa using hΦ a ha)).val_inf
    (on_eval Ψ fun a ha => letter a (by simpa using hΨ a ha)))

def scales : Scales (ℕ × ℝ) :=
  have : ((atTop : Filter ℕ).curry (atTop : Filter ℝ)).NeBot := ⟨fun h =>
    (eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 h)).exists.elim fun _ h => h.exists.elim fun _ => id⟩
  .ofFilter (atTop.curry atTop) (fun i => exp i.2) (fun _ => exp_pos _) ⟨Prod.fst, tendsto_fst.mono_left curry_le_prod⟩

theorem scales_factor (i : ℕ × ℝ) : scales.factor i = exp i.2 := rfl

theorem along {q : ℕ → ℝ → Prop} (h : ∀ᶠ m in atTop, ∀ᶠ x in atTop, q m x) : ∀ᶠ i : ℕ × ℝ in scales.filter, q i.1 i.2 :=
  (eventually_curry_iff.2 h).filter_mono (by unfold scales; exact @Scales.ofFilter_le _ _ (_) _ _ _)

instance : scales.IsFar := ⟨tendsto_atTop.2 fun b => along (.of_forall fun _ => tendsto_exp_atTop.eventually_ge_atTop b)⟩

variable {D : scales.DepthLimit (fun _ => Λ) Λ'} (L : scales.GroundLimit D (fun _ => G) G') (T : Samples P A)

theorem lim_far (h : Algebraic P atTop 𝓠 A) (u : ℝ) : L.SubLim (fun i => A (u + i.2)) (far L A u) := by
  simpa only [scales_factor, log_exp] using h.subLim_far L u

theorem lim_word {κ : Type} (Φ : Word (ℕ × ℕ × κ)) (c : κ → ℝ) {V : ℕ × ℝ → ℕ → ℝ → G.Sub} {V' : ℕ → ℝ → G'.Sub}
    (h : ∀ s v, L.SubLim (fun i => V i s v) (V' s v)) : L.SubLim (fun i => Φ.eval (branchLetter (V i) c)) (Φ.eval (branchLetter V' c)) := by
  induction Φ with
  | var a => exact (L.copy₂ _).sub (h _ _)
  | bot => exact .bot
  | top => exact .top
  | sup _ _ i j => exact i.sup j
  | inf _ _ i j => exact i.inf j

theorem lim_update (hA : Algebraic P atTop 𝓠 A) (o : ℕ) {V : ℕ × ℝ → ℕ → ℝ → G.Sub} {V' : ℕ → ℝ → G'.Sub}
    (h : ∀ s v, L.SubLim (fun i => V i s v) (V' s v)) (s v) :
    L.SubLim (fun i => update (V i) o (fun v => G.tensor.right (A (v + i.2))) s v) (update V' o (fun v => G'.tensor.right (far L A v)) s v) := by
  by_cases same : s = o
  · simpa only [same, update_self] using L.tensor.right (lim_far L hA v)
  · simpa only [update_of_ne same] using h s v

def frame (v : ℝ) : G'.Sub := L.limSub fun i => T.R i.1 v i.2

def sample (m : ℕ) (w v : ℝ) : G'.Sub := far L (T.R m (v - w)) w

variable (base : G.HasBaseCurve P) (hA : Algebraic P atTop 𝓠 A)
include base hA

theorem lim_frame (v : ℝ) : L.SubLim (fun i => T.R i.1 v i.2) (frame L T v) := by
  refine Scales.BundleLimit.HasLim.subLim (.of_approx_degGE fun ε pos => ?_)
  have hε : 0 < ε / 100 := by positivity
  obtain ⟨Q, -, θ, hθ, inv⟩ := hA _ hε
  exact ⟨_, (along (T.height hε hθ inv v base)).mono fun _ h => h.imp fun _ h => ⟨h.1, by linarith [h.2]⟩⟩

theorem exists_room : ∃ W, frame L T 0 = narrow W := by
  obtain ⟨g, hg⟩ := exists_rename_eq_narrow G ((Move.both IndexRelabelling.even (.refl ℕ)).trans (Move.both IndexRelabelling.even (.refl ℕ)))
  have lim := lim_frame L T base hA 0
  refine ⟨_, lim.eq ((L.rename _).sub ((L.rename g).sub lim)) (.of_forall fun i => ?_)⟩
  obtain ⟨V, hV⟩ := T.room i.1 0 i.2
  rw [hV]
  exact congrArg narrow ((congrArg _ (G.rename_rename_sub ..)).trans (hg V)).symm

theorem algebraic_frame : Algebraic (P.map D.hom) ⊤ 𝓠 (frame L T) := fun η pos => by
  obtain ⟨ε, hε, l₁, l₂⟩ : ∃ ε > (0 : ℝ), ε ≤ η / 100 ∧ √ε ≤ η / 100 :=
    ⟨min (η / 100) ((η / 100) ^ 2), by positivity, min_le_left _ _, sqrt_le_iff.2 ⟨by positivity, min_le_right _ _⟩⟩
  obtain ⟨Q, mem, θ, hθ, inv⟩ := hA ε hε
  have lim := lim_frame L T base hA
  refine ⟨Q, mem, .of_bounds (k := 100 / θ / ε) (N := max θ⁻¹ (exp (1 / (ε * θ ^ 2)))) hθ hθ (.of_forall fun v =>
    ⟨fun v' near => ((lim v).dist_le (lim v') (along (T.dist_le hε inv v near))).trans (by linarith), ?_, fun p mem _ large => ?_⟩)⟩
  · exact ((lim v).exists_degGE_near (along (T.height hε hθ inv v base))).imp fun S h => ⟨by rw [dist_comm]; linarith [h.2], h.1⟩
  · have key (a b : ℝ) : Tendsto (fun i : ℕ × ℝ => relAt P p (θ * exp v * exp i.2) (T.R i.1 a i.2) (T.R i.1 b i.2)) scales.filter
        (𝓝 (relAt (P.map D.hom) p (θ * exp v) (frame L T a) (frame L T b))) := by
      refine (((lim a).tendsto_lengthMod (lim b) (D.lim_smul_hom (θ * exp v) (P p))).div_const _).congr fun i => ?_
      rw [relAt, scales_factor]; ring
    exact (le_of_tendsto ((key _ _).add (key _ _)) (along (T.distAt_le hε hθ inv v base mem large))).trans (by linarith)

theorem exchangeable : Exchangeable (P.map D.hom) 𝓠 (far L A) (frame L T) (sample L T) := by
  refine ⟨hA.far L, algebraic_frame L T base hA, fun m c => by simpa only [sample, add_sub_cancel_left] using (T.closes m c).rational.far L,
    fun Φ ε pos => (eventually_atTop.1 (T.exchange Φ pos)).imp fun m₀ ex c V o all late => ?_⟩
  have (s : ℕ) : ∃ (level : ℕ → ℕ) (w : ℝ), (∀ᶠ m in atTop, (if s = o then m₀ else 0) ≤ level m) ∧
      ∀ v, L.SubLim (fun i => T.R (level i.1) (v - w) (w + i.2)) (V s v) := by
    obtain eq | ⟨m, le, w, eq⟩ : IsFrameOrHighLevelSample (frame L T) (sample L T) (if s = o then m₀ else 0) (V s) := by
      split_ifs with same; exacts [same ▸ late, all s]
    · exact ⟨id, 0, eventually_ge_atTop _, by simpa [eq] using lim_frame L T base hA⟩
    · exact ⟨fun _ => m, w, .of_forall fun _ => le, fun v => eq ▸ lim_far L (T.closes m _).rational w⟩
  choose level w large lim using this
  exact le_of_tendsto ((lim_word L Φ c lim).tendsto_val.sub (lim_word L Φ c (lim_update L hA o lim)).tendsto_val).abs
    (along ((large o).mono fun m le => ex (level o m) (by simpa using le) c o (level · m) w rfl))

def mixed (k : Embedding G.toBundle G.toBundle) (o m : ℕ) (a : ℕ × ℕ × ℝ) (x : ℝ) : G.Sub :=
  k.sub (branchLetter (update (fun _ v => T.R m v x) o fun v => G.tensor.right (A (v + x))) id a)

theorem tendsto_mixed (k : Embedding G.toBundle G.toBundle) (o : ℕ) (Φ : Word (ℕ × ℕ × ℝ)) :
    Tendsto (fun i : ℕ × ℝ => val (Φ.eval (mixed T k o i.1 · i.2))) scales.filter (𝓝 (val (Φ.eval (branchLetter (fun _ => frame L T) id)))) := by
  rw [(exchangeable L T base hA).val_eq Φ id (o := o) (fun _ => .inl rfl) rfl]
  simp only [mixed, ← Word.map_eval, Embedding.val_sub]
  exact (lim_word L Φ id (lim_update L hA o fun _ => lim_frame L T base hA)).tendsto_val

theorem isRandom [thick : IsThick 𝓠] [G.SplitPlaces] : IsRandom (P.map D.hom) 𝓠 (frame L T) := by
  have ex := exchangeable L T base hA
  refine ⟨thick, ex.frame, indep_of_exchangeable ex, ?_, fun r pos => ?_⟩
  · rintro s s' ne e c _ ⟨Φ, hΦ, rfl⟩
    obtain ⟨k, own, other⟩ := exists_isolate G s
    have letter m (u : Set (ℕ ⊕ ℕ)) (a : ℕ × ℕ × ℝ) (hs : a.1 = s ∨ a.1 = s' ∨ .inl a.1 ∈ u) (he : .inr a.2.1 ∈ u) :
        IsLetter P 𝓠 (T.σ m) (T.t m) (T.y m) u (mixed T k s' m a) := by
      unfold mixed branchLetter
      by_cases e₁ : a.1 = s
      · refine ⟨_, (hA.shift a.2.2).map (G.copy (.inr a.2.1 : ℕ ⊕ ℕ)), fun _ => G.on_copy he _, .inl ?_⟩
        simp only [e₁, update_of_ne ne, own]
        exact (T.closes m _).rename _
      simp only [other _ e₁]
      by_cases e₂ : a.1 = s'
      · exact ⟨_, (hA.shift a.2.2).map (G.copy (.inr a.2.1 : ℕ ⊕ ℕ)), fun _ => G.on_copy he _, .inr (by simp [e₂, add_comm])⟩
      · exact ⟨_, .of_rational ((T.closes m a.2.2).rational.map (place G a.1 a.2.1)), fun _ => on_place (by tauto) he _, .inr (by simp [e₂])⟩
    have lim Ψ := tendsto_mixed L T base hA k s' (.inf Φ Ψ)
    refine le_of_forall_pos_le_add fun ε pos => le_of_tendsto_of_tendsto
      ((lim (.sup (.var (s, e, c)) (.var (s', e, c)))).add (lim (.inf (.var (s, e, c)) (.var (s', e, c)))))
      (((lim (.var (s, e, c))).add (lim (.var (s', e, c)))).add_const ε) ?_
    have := along ((T.tendsto.eventually (exists_distributes (𝓠 := 𝓠) base Φ pos)).mono fun m h =>
      h _ _ (T.sample m) {.inr e} (mixed T k s' m) _ _ (fun a ha => letter m _ a (by simp) (by simpa using (hΦ a ha).2))
        (letter m _ (s, e, c) (.inl rfl) rfl) (letter m _ (s', e, c) (.inr (.inl rfl)) rfl))
    exact this
  · obtain ⟨a, lim⟩ := hA.exists_tendsto_val
    rw [ex.val_frame, (hA.subLim_far L 0).val_eq_of_tendsto (lim.comp (tendsto_far_frequency scales 0))]
    obtain ⟨k, own, other⟩ := exists_isolate G 0
    refine (exists_near_given base hA lim pos).imp fun q h => ⟨h.1, h.2.mono fun n h => ?_⟩
    have lim := tendsto_mixed L T base hA k 1 (.atLeast (fun e => .inf (.var (0, e, 0)) (.var (1, e, 0))) n ⌈(a - r) * n⌉₊)
    have given m e x : mixed T k 1 m (1, e, 0) x = G.tensor.right ((G.copy (.inr e : ℕ ⊕ ℕ)).sub (A x)) :=
      (other 1 one_ne_zero _ _).trans (by simp)
    simp only [Word.eval_atLeast, Word.eval, given] at lim
    have := along ((T.tendsto.eventually h).mono fun m h => h _ _ (T.sample m) (fun e => mixed T k 1 m (0, e, 0)) fun e => by
      unfold mixed branchLetter
      simpa [own, Ground.copy] using (T.closes m 0).rename (IndexRelabelling.factor (.inr e : ℕ ⊕ ℕ)))
    exact ge_of_tendsto lim this

end Frame

end FontaineMazurTheory.Monodromy
