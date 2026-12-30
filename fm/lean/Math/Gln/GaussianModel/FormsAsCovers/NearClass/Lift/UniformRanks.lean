import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.ChangeOfValues
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Heart
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.Main
import Gln.GaussianModel.AllRanks.LefschetzLift.AmbientSpaces

noncomputable section
namespace FormsAsCovers.Near.Lift
open CategoryTheory RamanujanBound RamanujanBound.Axes Sheaf Grand GaussianFoundations.Laurent Function
open GaussianFoundations (Site)
open QuaternionForms
open Grand.Lift (Carrier moduleProduct vec lies_range)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Cardinal
variable {G B 𝕊 A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike 𝕊 B] [AddSubgroupClass 𝕊 B] {𝒜 : G → 𝕊} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} [Ring A] {𝔽 : Frame A 𝔸} {K R S : Type} [OpField K] [Ring R] [BigLength R] [Ring S] [BigLength S] (𝕍 : Ambient 𝔽 K) {s : Scale r}
  {ν : PolyFun G →ₗ[ℝ] ℝ}

structure Corner (M M' : Carrier K R) (t : ℝ) where
  m : K →+* K
  lies (a) : Lies (.range odd \ 𝕍.S) (m a)
  u : K
  norm : ‖u‖ = t
  i : M'.V →ₗ[R] M.V
  p : M.V →ₗ[R] M'.V
  p_i (v) : p (i v) = v
  i_p (v) : i (p v) = M.φ (m u) v
  comm {x} : Lies (𝕍.S ∪ (.range odd)ᶜ) x → ∀ v, i (M'.φ x v) = M.φ x (i v)

theorem exists_corner (M : Carrier K R) {t : ℝ} (p : 0 ≤ t) (l : t ≤ 1) : ∃ M' : Carrier K R, moduleLength R M'.V = .ofReal t * moduleLength R M.V ∧ Nonempty (Corner 𝕍 M M' t) := by
  classical
  obtain ⟨j, -, out⟩ := Grand.Lift.exists_fix Set.countable_empty 𝕍.countable
  replace out t := out t id
  obtain ⟨w, e⟩ : ∃ w : Site ↪ Site, ∀ t, w t = if t ∈ .range odd \ 𝕍.S then j (even t) else t :=
    ⟨⟨fun t => if t ∈ .range odd \ 𝕍.S then j (even t) else t, fun a b => by
      dsimp only; have := out (even a); have := out (even b); split_ifs <;> grind [Embedding.apply_eq_iff_eq]⟩, fun _ => rfl⟩
  obtain ⟨u, idem, rfl⟩ := exists_idempotent K p l
  let m : K →+* K := moveHom (odd.trans j)
  have comm x : Commute (M.φ (m u)) (M.φ (moveHom w x)) := ((lies_range ..).apart (lies_range ..) (Set.disjoint_range_iff.2 fun a b => by
    rw [e]; split_ifs with n
    exacts [fun e => Grand.Lift.even_not_odd b ⟨a, j.injective e⟩, fun e => n (e ▸ out _)])).commute.map M.φ
  let W : Carrier K R := ⟨M.V, M.φ.comp (moveHom w), M.fin⟩
  refine ⟨W.sub (X := (M.φ (m u)).range) (by rintro _ ⟨x, rfl⟩ _ ⟨v, rfl⟩; exact ⟨_, congr($(comm x) v)⟩),
    by simpa using! Grand.Lift.gauge_range (ParametrisedFamilies.gauge R) (by simpa using M.fin) (M.φ.comp m) u,
    ⟨m, fun _ => (lies_range ..).mono (Set.range_subset_iff.2 fun _ => out _), u, rfl, Submodule.subtype _, (M.φ (m u)).rangeRestrict,
      fun v => Subtype.ext ((LinearMap.IsIdempotentElem.mem_range_iff ((IsIdempotentElem.map idem m).map M.φ)).1 v.2), fun _ => rfl, fun {x} o v => ?_⟩⟩
  exact congr(M.φ $((move_eq (g := 1) w o fun t n => ((e t).trans (ite_eq_right (by grind))).symm).trans (one_smul ..)) v.1)

variable {𝕍} {M M' : Carrier K R} {t : ℝ}

abbrev Carry.carrier (c : Carry R S) (M : Carrier K R) (k : c.Keeps M.V) : Carrier K S := ⟨c.obj M.V, c.ring.comp M.φ, k.trans_ne M.fin⟩

def Corner.carry (C : Corner 𝕍 M M' t) (c : Carry R S) (k) {W : Carrier K S} (e : c.obj M'.V ≃ₗ[S] W.V) (h : ∀ x v, e (c.up (M'.φ x) v) = W.φ x (e v)) :
    Corner 𝕍 (c.carrier M k) W t :=
  ⟨C.m, C.lies, C.u, C.norm, c.up C.i ∘ₗ e.symm, e ∘ₗ c.up C.p, fun v => by simp [c.up_up, LinearMap.ext (f := C.p ∘ₗ C.i) (g := .id) C.p_i],
    fun v => by simp [c.up_up, LinearMap.ext (f := C.i ∘ₗ C.p) C.i_p]; rfl, fun {x} o => e.surjective.forall.2 fun v => by
      change c.up C.i (e.symm _) = c.up (M.φ x) (c.up C.i (e.symm _))
      simp [← h, c.up_up, LinearMap.ext (f := C.i ∘ₗ M'.φ x) (g := M.φ x ∘ₗ C.i) (C.comm o)]⟩

def Source.homOn (N : Source 𝔽 𝕍.σ 𝕍.S) (f : M.V →ₗ[R] M'.V) (h : ∀ {x}, Lies (𝕍.S ∪ (.range odd)ᶜ) x → ∀ v, f (M.φ x v) = M'.φ x (f v)) :
    (N.mono 𝕍.subset).sheaf 𝕍 M ⟶ (N.mono 𝕍.subset).sheaf 𝕍 M' := ⟨f.compLeft ℕ, fun a _ => funext fun _ => h (𝕍.lies a) _, fun g => by
  obtain ⟨s, e, o⟩ := N.generators g
  change moduleProduct M.φ (N.sec g) ≤ (moduleProduct M'.φ (N.sec g)).comap (f.compLeft ℕ)
  rw [← e, Grand.Lift.moduleProduct_span_le_iff]
  intro ξ m v
  rw [Submodule.mem_comap, show f.compLeft ℕ (vec M.φ ξ v) = vec M'.φ ξ (f v) from funext fun i => h ((o ξ m i).mono Set.subset_union_left) v]
  exact Grand.Lift.vec_mem (Submodule.subset_span m) _⟩

variable [NeZero r] [FineAxes 𝔸]

theorem Corner.rk_eq [Algebra ℚ R] (C : Corner 𝕍 M M' t) (D : DeformedStability 𝔽 R s ν) (a : Arrow 𝕍) : D.rk (a.on M') = t * D.rk (a.on M) := by
  have c x {y} (o : Lies (𝕍.S ∪ (.range odd)ᶜ) y) := Grand.Lift.commute_spare (C.lies x) o
  have pc {x} (o : Lies (𝕍.S ∪ (.range odd)ᶜ) x) v : C.p (M.φ x v) = M'.φ x (C.p v) :=
    LeftInverse.injective C.p_i (by rw [C.comm o, C.i_p, C.i_p]; exact congr($((c C.u o).map M.φ) v))
  let w (N : Source 𝔽 𝕍.σ 𝕍.S) x := (N.mono 𝕍.subset).times 𝕍 M (N.mono 𝕍.subset) (fun b => c x (𝕍.lies b)) fun g => N.smul_mem g ((C.lies x).mono fun _ => And.right)
  have retract {E F E' F' : Sheaf 𝔽 R} (u : E' ⟶ E) (f : E ⟶ F) (v : F ⟶ F') {g} (e : ∀ x, lin v (lin f (lin u x)) = lin g x) : D.rk g ≤ D.rk f := by
    rw [← show u ≫ f ≫ v = g from Subtype.ext (LinearMap.ext e), DeformedStability.rk, Functor.map_comp, Functor.map_comp]
    exact (Hall.Angles.RankFn.right ..).trans (Hall.Angles.RankFn.left ..)
  have e₁ v : C.i (M'.φ a.x (C.p v)) = M.φ (C.m C.u) (M.φ a.x v) := (congrArg _ (pc a.own.2.2 v).symm).trans (C.i_p _)
  rw [(retract (a.src.homOn C.i C.comm) (a.on M ≫ w a.tgt C.u) (a.tgt.homOn C.p pc) (g := a.on M') fun v : ℕ → M'.V => funext fun i =>
      show C.p (M.φ _ (M.φ _ (C.i (v i)))) = M'.φ _ (v i) by rw [← e₁, C.p_i, C.p_i]).antisymm
    (retract (a.src.homOn C.p pc) (a.on M') (a.tgt.homOn C.i C.comm) fun v : ℕ → M.V => funext fun i => e₁ (v i))]
  refine .trans ?_ (congrArg (· * _) C.norm)
  obtain ⟨H, e⟩ := D.exists_sections (fun N : Source 𝔽 𝕍.σ 𝕍.S => (N.mono 𝕍.subset).sheaf 𝕍 M) (inducedFunctor _) (fun _ => rfl) (fun _ _ => id) fun _ _ => id
  refine (e a.src a.tgt _).symm.trans (.trans ?_ (congrArg _ (e a.src a.tgt _)))
  exact H.len_scale a.tgt a.src (p := a.on M) ((diag M.φ).comp C.m) (fun x => (w a.tgt x).2)
    (fun x => ⟨w a.src x, fun y : ℕ → M.V => funext fun i => congr($((c x a.own.2.2).symm.map M.φ) (y i))⟩) fun _ => rfl

theorem Carry.rk_eq (c : Carry R S) (D : DeformedStability 𝔽 S s ν) (a : Arrow 𝕍) (k p q) : D.rk (c.hom p q (a.on M)) = D.rk (a.on (c.carrier M k)) := by
  obtain ⟨u, e, i⟩ := c.exists_compare 𝕍 _ (M' := c.carrier M k) p (.refl ..) fun _ _ => rfl
  obtain ⟨v, f, j⟩ := c.exists_compare 𝕍 _ (M' := c.carrier M k) q (.refl ..) fun _ _ => rfl
  refine D.rk_square u v i j (congrArg (ENNReal.toReal · • _) k.symm) fun x => funext fun i => (f ..).trans (.trans ?_ (congrArg (c.up (M.φ a.x)) (e x i).symm))
  exact (c.up_up (diag M.φ a.x) (.proj i) x).trans (c.up_up (.proj i : (ℕ → M.V) →ₗ[R] _) (M.φ a.x) x).symm

theorem Carry.exists_sections [Algebra ℚ S] (c : Carry R S) (D : DeformedStability 𝔽 S s ν) {I : Type} (E : I → Sheaf 𝔽 R) (k : ∀ i g, c.Keeps ((both E i).sec g)) :
    ∃ H : Sections (Subtype.val : Set.range E → _) ν (s.b₁.toNat • 𝔽.h), ∀ i j f, ∃ p q, (moduleLength H.R' (H.im j i f)).toReal = D.rk (c.hom p q f) := by
  let T : InducedCategory _ (both E) ⥤ Sheaf 𝔽 S := ⟨fun i => c.sheaf _ (k i), fun f => c.hom _ _ f.hom, fun _ => Subtype.ext (LinearMap.ext c.up_id),
    fun f g => Subtype.ext (LinearMap.ext fun x => (c.up_up (lin f.hom) (lin g.hom) x).symm)⟩
  have : T.Additive := ⟨fun {_ _ f g} => Subtype.ext (c.up.map_add (lin f.hom) (lin g.hom))⟩
  obtain ⟨H, e⟩ := D.exists_sections E T (fun _ => rfl) (fun _ _ => c.hom_inj) fun _ _ => c.short _ _ _
  exact H.exists_range (fun _ _ f x => ∃ p q, x = D.rk (c.hom p q f)) fun i j f => ⟨k (.inl i), k (.inl j), e i j f⟩

variable (deform : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], DeformedStability 𝔽 R s ν)

variable (𝕍) in
def IsLiftRank (ρ : Arrow 𝕍 → ℝ) : Prop := ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R) (M : Carrier K R),
  0 < (moduleLength R M.V).toReal ∧ ∀ a : Arrow 𝕍, (deform R).rk (a.on M) = (moduleLength R M.V).toReal * ρ a

theorem exists_card {I : Type} (X : I → Type) : ∃ κ, ∀ i, #(X i) ≤ κ := ⟨_, Cardinal.le_sum fun i => #(X i)⟩

variable [Algebra ℚ K]

variable (𝕍) in
theorem exists_proportional [Algebra ℚ R] {I : Type} (M : I → Carrier K R) (κ : Cardinal.{0}) : ∃ ρ, IsLiftRank 𝕍 deform ρ ∧
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S) (c : Carry R S), (∀ (M : Type) [AddCommGroup M] [Module R M], #M ≤ κ → moduleLength R M ≠ ⊤ → c.Keeps M) ∧
      ∀ i, ∃ k, ∀ a, (deform S).rk (Arrow.on a (c.carrier (M i) k)) = (moduleLength R (M i).V).toReal * ρ a := by
  obtain ⟨W, φ, -⟩ := Grand.Lift.exists_values K
  let M₀ : Carrier K W.R := ⟨W.V, φ, W.fin⟩
  obtain ⟨l, hl, pos⟩ : ∃ l, (moduleLength W.R W.V).toReal = l ∧ 0 < l := ⟨_, rfl, W.pos⟩
  let n i := (moduleLength R (M i).V).toReal
  have n0 i : 0 ≤ n i := ENNReal.toReal_nonneg
  choose P p C using fun i => exists_corner 𝕍 (M i) (t := l / (l + n i)) (by have := n0 i; positivity) (div_le_one_of_le₀ (by simpa using n0 i) (by linarith [n0 i]))
  choose Q q C₀ using fun i => exists_corner 𝕍 M₀ (t := n i / (l + n i)) (by have := n0 i; positivity) (div_le_one_of_le₀ (by simpa using pos.le) (by linarith [n0 i]))
  obtain ⟨⟨μ, le⟩, μ', le'⟩ := And.intro (exists_card fun i => (M i).V) (exists_card fun i => (Q i).V)
  obtain ⟨S, _, _, _, c, d, k, k₀, glue⟩ := exists_glue₂ P Q (fun i => by
    rw [p, q, ← ENNReal.ofReal_toReal (M i).fin, ← ENNReal.ofReal_toReal M₀.fin, ← ENNReal.ofReal_mul' (n0 i), ← ENNReal.ofReal_mul' ENNReal.toReal_nonneg]
    exact congrArg _ (by rw [hl]; ring)) (κ ⊔ (μ ⊔ (μ' ⊔ #W.V)))
  have w := k₀ M₀.V (by simp [M₀]) M₀.fin
  refine ⟨fun a => (deform S).rk (a.on (d.carrier M₀ w)) / l, ⟨S, _, ‹_›, ‹_›, d.carrier M₀ w, ?_⟩, S, _, ‹_›, ‹_›, c,
    fun M _ _ l => k M (l.trans le_sup_left), fun i => ⟨k _ ((le i).trans (by simp)) (M i).fin, fun a => ?_⟩⟩
  · rw [show moduleLength S (d.carrier M₀ w).V = _ from w, hl]; exact ⟨pos, fun _ => (mul_div_cancel₀ _ pos.ne').symm⟩
  obtain ⟨e, comm⟩ := glue i
  let V := d.carrier (Q i) (k₀ _ ((le' i).trans (by simp)) (Q i).fin)
  have := (((C i).some.carry c (k _ ((le i).trans (by simp)) (M i).fin) (W := V) e comm).rk_eq (deform S) a).symm.trans
    (((C₀ i).some.carry d w (W := V) (.refl ..) fun _ _ => rfl).rk_eq (deform S) a)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj' (by linarith [n0 i])] at this
  rw [← mul_div_assoc, ← this, mul_div_cancel_left₀ _ pos.ne']

variable (𝕍) in
theorem exists_ranks : ∃ ρ, IsLiftRank 𝕍 deform ρ ∧ Ranks 𝕍 (s.b₁.toNat • 𝔽.h) ν {p | p.2 = ρ p.1} := by
  by_contra! bad
  simp only [Ranks, Realised, not_forall] at bad
  choose R _ _ _ I M bad using fun ρ : Subtype _ => bad ρ.1 ρ.2
  choose J E has using fun ρ => exists_has 𝕍 (M ρ)
  obtain ⟨⟨κ, le⟩, κ', le'⟩ := And.intro (exists_card fun p : Σ ρ, I ρ => (M p.1 p.2).V) (exists_card fun p : Σ ρ, (J ρ ⊕ J ρ × J ρ) × 𝔽.nef => (both (E p.1) p.2.1).sec p.2.2)
  obtain ⟨T, _, _, _, joint⟩ := exists_joint R (κ ⊔ κ')
  choose c keeps using joint
  have k ρ i := keeps ρ (M ρ i).V ((le ⟨ρ, i⟩).trans le_sup_left) (M ρ i).fin
  obtain ⟨μ, le⟩ := exists_card fun p : Σ ρ, (J ρ ⊕ J ρ × J ρ) × 𝔽.nef => (c p.1).obj ((both (E p.1) p.2.1).sec p.2.2)
  obtain ⟨ρ, good, S, _, _, _, d, keeps', rk⟩ := exists_proportional 𝕍 deform (fun p : Σ ρ, I ρ => (c p.1).carrier _ (k p.1 p.2)) μ
  obtain ⟨ρ, rfl⟩ : ∃ x : Subtype (IsLiftRank 𝕍 deform), x.1 = ρ := ⟨⟨ρ, good⟩, rfl⟩
  have all i g : ((c ρ).comp d).Keeps ((both (E ρ) i).sec g) :=
    have k := keeps ρ _ ((le' ⟨ρ, i, g⟩).trans le_sup_right) ((both (E ρ) i).finite g)
    (keeps' _ (le ⟨ρ, i, g⟩) (k.trans_ne ((both (E ρ) i).finite g))).trans k
  obtain ⟨H, e⟩ := ((c ρ).comp d).exists_sections (deform S) (E ρ) all
  refine bad ρ ⟨_, H, fun i => ⟨has ρ i, fun ⟨a, _⟩ m => ?_⟩⟩
  obtain ⟨⟨p, q, e⟩, k', rk⟩ := And.intro (e ⟨_, (has ρ i).sheaf _⟩ ⟨_, (has ρ i).sheaf _⟩ (a.on (M ρ i))) (rk ⟨ρ, i⟩)
  exact e.trans ((((c ρ).comp d).rk_eq _ a (k'.trans (k ρ i)) p q).trans ((rk a).trans (congrArg₂ (ENNReal.toReal · * ·) (k ρ i) (Eq.symm m))))

end FormsAsCovers.Near.Lift
