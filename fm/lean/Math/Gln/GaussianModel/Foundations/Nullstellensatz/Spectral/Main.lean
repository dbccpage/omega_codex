import Gln.GaussianModel.Foundations.Nullstellensatz.Spectral.Points

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Spectrum
open Galois Equiv Lin.Sub

variable {K L N : Lin} [Sited K] [Sited L] [Sited N] {V : ℕ → Type} {ι κ : Type} [Finite ι] [Finite κ] {i : SitedFieldEmbedding K L} {B : Family V L}

variable (i B) in
def Block (A : L.Sub ι) : Prop := ∀ ⦃N : Lin⦄ [Sited N] (σ : SitedFieldEmbedding L N), Scalars (σ.comp i) → (∀ n a, Free (σ (B n a))) → Free (σ A)

theorem Block.prod {A : L.Sub ι} {A' : L.Sub κ} (h : Block i B A) (k : Block i B A') : Block i B (A.prod A') :=
  fun _ _ σ s b => by simpa using free_prod (h σ s b) (k σ s b)

theorem Block.top : Block i B (⊤ : L.Sub ι) := fun _ _ _ s _ => by simpa using s.free (⊤ : K.Sub ι)
theorem Block.bot : Block i B (⊥ : L.Sub ι) := fun _ _ _ s _ => by simpa using s.free (⊥ : K.Sub ι)

variable (i B) in
theorem exists_normal {n} (e : Term V n) : ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (A : L.Sub α) (g : Mat β α) (f : Mat β (Fin n)), Block i B A ∧
    ∀ {N : Lin} [Sited N] (φ : Lax L N), (∀ (ι : Type) [Finite ι] (k) (X : L.Sub ι), φ (perm k X) = perm k (φ X)) →
      e.eval (fun n a => φ (B n a)) = ((φ A).comap g).map f := by
  let p {ι : Type} [Finite ι] (C : ∀ (N : Lin) [Sited N], Lax L N → N.Sub ι) := ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (A : L.Sub α) (g : Mat β α)
    (f : Mat β ι), Block i B A ∧ ∀ {N : Lin} [Sited N] (φ : Lax L N), (∀ (ι : Type) [Finite ι] (k) (X : L.Sub ι), φ (perm k X) = perm k (φ X)) →
      C N φ = ((φ A).comap g).map f
  have key {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) {C D} : p C → p D → p fun N _ φ => C N φ ⊓ comap m (D N φ) := by
    rintro ⟨α, β, _, _, A, g, f, b, e⟩ ⟨α', β', _, _, A', g', f', b', e'⟩
    refine ⟨_, _, inferInstance, inferInstance, (A.prod A').prod ⊥, (g.prod g').pair (f'.comp .snd - m.comp (f.comp .fst)), f.comp .fst,
      (b.prod b').prod .bot, fun {N} _ φ h => ?_⟩
    beta_reduce; rw [e φ h, e' φ h]; clear e e' h p b b'; ext x
    simp only [Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_comap, (Equiv.sumArrowEquivProdArrow β β' N.M).symm.surjective.exists]
    simp [Equiv.sumArrowEquivProdArrow, ← Pi.sub_def, sub_eq_zero]; grind
  have top {ι : Type} [Finite ι] : p fun N _ _ => (⊤ : N.Sub ι) := ⟨ι, ι, ‹_›, ‹_›, ⊤, 1, 1, .top, by simp⟩
  change p fun N _ φ => e.eval fun n a => φ (B n a)
  induction e with
  | @var n a => exact ⟨Fin n, Fin n, inferInstance, inferInstance, B _ a, 1, 1, fun _ _ _ _ b => b _ a, by intros; simp⟩
  | top => exact top
  | inf e e' h k => simpa using key 1 h k
  | comap m e h => simpa using key m top h
  | map m e h => obtain ⟨α, β, _, _, A, g, f, b, e⟩ := h; exact ⟨α, β, ‹_›, ‹_›, A, g, m.comp f, b, fun φ h => by simp [e φ h, Lin.Sub.map_map]⟩
  | copy k e h =>
    obtain ⟨α, β, _, _, A, g, f, b, e⟩ := h
    exact ⟨α, β, ‹_›, ‹_›, perm k A, g, f, fun _ _ σ s t => by simpa using (b σ s t).perm k, fun φ h => by simp [e φ h, h]⟩

theorem Block.exists_pair {A : L.Sub ι} (h : Block i B A) (s : Scalars i) (b : ∀ n a, Free (B n a)) (g : Mat κ ι) :
    ∃ (c r : ℝ) (a a' : L.Sub Unit), Block i B a ∧ Block i B a' ∧ ∀ {N Ω : Lin} [Sited N] [Tensor Ω] (σ : SitedFieldEmbedding L N) {φ : Lax N Ω},
      Scalars (σ.comp i) → (∀ n a, Free (σ (B n a))) → Good φ → rk ((φ (σ A)).comap g) = c - r * rk (φ (σ a) ⊔ φ (σ a')) := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨Nat.card κ, 0, ⊤, ⊤, .top, .top, by simp [show A = ⊤ from top_unique fun x _ => Subsingleton.elim 0 x ▸ zero_mem A]⟩
  obtain ⟨Φ, p, d, d'⟩ := s.exists_packing ι A (i (map g ⊤))
  have j {N : Lin} [Sited N] (σ : SitedFieldEmbedding L N) {A : L.Sub ι} (d : Indep A (i Φ)) : Indep (σ A) (σ.comp i Φ) := d.imp fun _ => .imp σ.on σ.on
  have k {A : L.Sub ι} (h : Block i B A) (d : Indep A (i Φ)) : Block i B (pack (i Φ) A) :=
    fun _ _ σ s b => by simpa using (s.freePacking p).free_pack (h σ s b) (j σ d)
  refine ⟨Nat.card κ + rk A, Nat.card ι, _, _, k (fun _ _ _ s _ => s.free _) d', k h d, fun σ φ s b good => ?_⟩
  obtain ⟨q, x, e⟩ := s.map_pack good p (h σ s b) (j σ d)
  obtain ⟨-, y, f⟩ := s.map_pack good p (s.free (map g ⊤)) (j σ d')
  obtain ⟨τ, -, t⟩ := s.good good
  replace t := t (map g ⊤)
  simp only [SitedFieldEmbedding.comp_apply] at q x e y f t
  rw [Hom.map_pack, Hom.map_pack, e, f, ← q.packs.pack_sup y.base x.base, q.rk_pack (y.sup_left x), ← t, Hom.map_map, Lax.map_top, rk_comap, exc,
    good.rk_eq (h σ s b), σ.rk_eq, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]; ring

variable [Complete L] [Complete N]

def IsTypeAt (B : Family V L) (x : Stone L) (τ : TermValueList V) : Prop := ∀ {Ω : Lin} [Tensor Ω] {φ : Lax L Ω}, Good φ →
  (∀ {a b}, Free a → Free b → rk (φ a ⊔ φ b) = theta a b x) → Family.type (fun n a => φ (B n a)) = τ

def typeAt (B : Family V L) (x : Stone L) : TermValueList V := Classical.epsilon (IsTypeAt B x)

open Classical in
def label (B : Family V L) : Label L (TermValueList V) := if h : Measurable (typeAt B) then (stone L).map _ h else (stone L).map fun _ => 0

section
variable (s : Scalars i) (b : ∀ n a, Free (B n a))
include s b

omit [Complete L] in
theorem exists_formula (e) : ∃ (F : ℝ × ℝ → ℝ) (a₁ a₂ a₃ a₄ : L.Sub Unit), Measurable F ∧ Block i B a₁ ∧ Block i B a₂ ∧ Block i B a₃ ∧ Block i B a₄ ∧
    ∀ {N Ω : Lin} [Sited N] [Tensor Ω] (σ : SitedFieldEmbedding L N) {φ : Lax N Ω}, Scalars (σ.comp i) → (∀ n a, Free (σ (B n a))) → Good φ →
      Family.type (fun n a => φ (σ (B n a))) e = F (rk (φ (σ a₁) ⊔ φ (σ a₂)), rk (φ (σ a₃) ⊔ φ (σ a₄))) := by
  obtain ⟨α, β, _, _, A, g, f, h, q⟩ := exists_normal i B e.2
  obtain ⟨c, r, a₁, a₂, h₁, h₂, p⟩ := h.exists_pair s b g
  obtain ⟨c', r', a₃, a₄, h₃, h₄, p'⟩ := (h.prod .bot).exists_pair s b (g.pair f)
  refine ⟨fun x => c - r * x.1 - (c' - r' * x.2), a₁, a₂, a₃, a₄, by fun_prop, h₁, h₂, h₃, h₄, fun σ φ s b good => ?_⟩
  refine (congrArg rk (q (φ.comp σ.toLax) (by simp [good.map_perm]))).trans ?_
  dsimp only; rw [← p σ s b good, ← p' σ s b good]
  simp only [Lax.comp_apply, Lax.map_prod, Lax.map_bot, comap_pair_prod]; linarith [rk_exact f ((φ (σ A)).comap g)]

theorem isTypeAt (x) : IsTypeAt B x (typeAt B x) := by
  choose F a₁ a₂ a₃ a₄ _ h₁ h₂ h₃ h₄ q using exists_formula s b
  refine Classical.epsilon_spec (p := IsTypeAt B x) ⟨fun e => F e (theta (a₁ e) (a₂ e) x, theta (a₃ e) (a₄ e) x), fun g t => funext fun e => ?_⟩
  exact (q e (.id L) s b g).trans (congrArg _ (Prod.ext (t (h₁ e (.id L) s b) (h₂ e (.id L) s b)) (t (h₃ e (.id L) s b) (h₄ e (.id L) s b))))

theorem exists_coordinate (e) : ∃ u : Label L ℝ, ∀ {N : Lin} [Sited N] [Complete N] (σ : SitedFieldEmbedding L N), Scalars (σ.comp i) → (∀ n a, Free (σ (B n a))) →
    ∃ m, (stone N).map (typeAt (fun n a => σ (B n a)) · e) m = u.image σ.toEmb := by
  obtain ⟨F, a₁, a₂, a₃, a₄, m, h₁, h₂, h₃, h₄, q⟩ := exists_formula s b e
  have f {a : L.Sub Unit} (h : Block i B a) : Free a := h (.id L) s b
  refine ⟨((stone L).map _ ((isLevelFunctionOf_theta_specFlag (f h₁) (f h₂)).1.prodMk (isLevelFunctionOf_theta_specFlag (f h₃) (f h₄)).1)).map F m, fun {N} _ _ σ s b => ?_⟩
  have g {a : L.Sub Unit} (h : Block i B a) : Free (σ a) := h σ s b
  have k := (isLevelFunctionOf_theta_specFlag (g h₁) (g h₂)).1.prodMk (isLevelFunctionOf_theta_specFlag (g h₃) (g h₄)).1
  rw [show (typeAt (fun n a => σ (B n a)) · e) = fun x => F (theta (σ a₁) (σ a₂) x, theta (σ a₃) (σ a₄) x) from funext fun x => by
    obtain ⟨Ω, _, _, φ, good, t⟩ := exists_point s x
    rw [← isTypeAt s b x good t, q σ s b good, t (g h₁) (g h₂), t (g h₃) (g h₄)]]
  refine ⟨m.comp k, ?_⟩
  rw [← (stone N).map_map (k := k) (l := m), Label.image_map]; congr 1
  apply Label.ext_prod <;> rw [← Label.image_map, Label.map_map, Label.map_map]
  exacts [(image_theta (f h₁) (f h₂) σ (g h₁) (g h₂)).symm, (image_theta (f h₃) (f h₄) σ (g h₃) (g h₄)).symm]

theorem measurable_typeAt : Measurable (typeAt B) := measurable_pi_iff.2 fun e => let ⟨_, h⟩ := exists_coordinate s b e; (h (.id L) s b).1

theorem label_eq : label B = (stone L).map _ (measurable_typeAt s b) := dite_eq_left _

theorem image_label (σ : SitedFieldEmbedding L N) (s' : Scalars (σ.comp i)) (b' : ∀ n a, Free (σ (B n a))) : (label B).image σ.toEmb = label fun n a => σ (B n a) := by
  refine Label.ext_of_generators MeasurableSpace.pi_eq_generateFrom_projections ?_
  rintro _ ⟨e, W, w, rfl⟩
  suffices h : ((label B).image σ.toEmb).map (· e) = (label fun n a => σ (B n a)).map (· e) from
    ⟨by simpa [w] using congrArg (· W) h, by simpa [w] using congrArg (· Wᶜ) h⟩
  obtain ⟨u, h⟩ := exists_coordinate s b e
  rw [label_eq s b, label_eq s' b', ← Label.image_map, Label.map_map, Label.map_map, (h σ s' b').2]
  exact congrArg (Label.image · σ.toEmb) (h (.id L) s b).2

end

def space (F : SubField N) : Lin := F.toClass.lin
instance (F : SubField N) : Sited (space F) := F.toClass.stableClassSited F.perm_mem
instance instCompleteSpace (F : SubField N) : Complete (space F) := F.toClass.complete_lin F.closed
def incl (F : SubField N) : SitedFieldEmbedding (space F) N := ⟨F.toClass.emb, F.toClass.incl_perm F.perm_mem⟩

def generated (i : SitedFieldEmbedding K N) (B : Family V N) : SubField N := sInf {F | (∀ (ι : Type) [Finite ι] (X : K.Sub ι), F (i X)) ∧ ∀ n a, F (B n a)}

def generators (i : SitedFieldEmbedding K N) (B : Family V N) : Family V (space (generated i B)) :=
  fun n a => Class.toLin _ (B n a) (SubField.sInf_apply.2 fun _ h => h.2 n a)

def spec (i : SitedFieldEmbedding K N) (B : Family V N) : Label N (TermValueList V) := (label (generators i B)).image (incl _).toEmb

theorem spec_eq (s : Scalars i) (b : ∀ n a, Free (B n a)) (σ : SitedFieldEmbedding L N) : spec (σ.comp i) (fun n a => σ (B n a)) = (label B).image σ.toEmb := by
  let F := generated (σ.comp i) fun n a => σ (B n a)
  obtain ⟨τ, t⟩ := σ.exists_lift (incl F) fun _ _ X =>
    SubField.sInf_apply.1 (F.toClass.incl_mem X) σ.range ⟨fun _ _ _ => σ.range_self _, fun _ _ => σ.range_self _⟩
  obtain ⟨j, u⟩ := (incl F).exists_lift (σ.comp i) fun _ _ X => ⟨F.toClass.toLin _ (SubField.sInf_apply.2 fun _ h => h.1 _ X), trivial, rfl⟩
  have e : τ.comp j = i := SitedFieldEmbedding.ext fun _ _ X => σ.eq_iff.1 ((t _).trans (u X))
  have f (n a) : τ (generators _ _ n a) = B n a := σ.eq_iff.1 (t _)
  have back {ι : Type} [Finite ι] {A : (space F).Sub ι} (h : Free (τ A)) : Free A := fun _ _ X d => by
    rw [← τ.rk_eq]; simpa [tens] using h (X := τ X) (d.imp fun _ => .imp τ.on τ.on)
  rw [← e] at s; replace b n a := (f n a).symm ▸ b n a
  have := image_label (i := j) ⟨s.packings, fun X => back (s.free X)⟩ (fun n a => back (b n a)) τ s b
  simp only [f] at this
  rw [← this]; exact Label.ext fun _ _ => (t _).symm

theorem exists_submodules {i : SitedFieldEmbedding K N} {𝒜 : ∀ {ι : Type} [Finite ι], N.Sub ι → Prop} (h : IsModule i @𝒜) :
    ∃ (L : Lin) (_ : Sited L) (_ : Complete L) (σ : SitedFieldEmbedding L N) (j : SitedFieldEmbedding K L) (r : ∀ {ι : Type} [Finite ι], N.Sub ι → L.Sub ι),
      σ.comp j = i ∧ Scalars j ∧ (∀ X : L.Sub Unit, Tight @𝒜 (σ X)) ∧ (∀ {ι : Type} [Finite ι] {X : N.Sub ι}, Tight @𝒜 X → σ (r X) = X) ∧
      (∀ {ι : Type} [Finite ι] {A : N.Sub ι}, 𝒜 A → Free (r A)) ∧
      (∀ {V} {B : Family V N}, (∀ n a, 𝒜 (B n a)) → spec i B = (label fun n a => r (B n a)).image σ.toEmb) ∧
      ∀ {Ω : Lin} [Sited Ω] {φ : Lax L Ω}, Good φ → Realises ∅ @𝒜 fun A => φ (r A) := by
  have c := h.toIsCommutative
  let T : SubField N := ⟨IsCommutative.tight c, fun κ _ => IsSeqClosed.isClosed fun X Y x lim ι _ A a d => by
    obtain ⟨S, s, o, ox⟩ := Site.exists_large ((eventually_on A).and (eventually_countable_forall.2 fun n => eventually_on (X n)))
    obtain ⟨g, d, k, e, f⟩ := ((eventually_disjoint s).and (eventually_conj d)).exists
    rw [← (perm k).rk_eq, perm_tens, e, f, ← (perm g).rk_eq A]
    exact (isClosed_eq (f := fun X => rk ((perm g A).tens X)) (g := fun X => rk (perm g A) * rk X) (by fun_prop) (by fun_prop)).mem_of_tendsto lim
      (.of_forall fun n => x n (c.perm_mem a (by simp)) (On.indep (On.image o g) (ox n) d.symm)), fun g _ x _ _ A a i => by
    rw [← (perm g⁻¹).rk_eq, perm_tens]; simpa using x (c.perm_mem (g := g⁻¹) a (by simp)) (by simpa using i.perm g⁻¹)⟩
  obtain ⟨L, _, _, σ, r, t, e⟩ : ∃ (L : Lin) (_ : Sited L) (_ : Complete L) (σ : SitedFieldEmbedding L N) (r : ∀ {ι : Type} [Finite ι], N.Sub ι → L.Sub ι),
      (∀ {ι : Type} [Finite ι] (X : L.Sub ι), Tight @𝒜 (σ X)) ∧ ∀ {ι : Type} [Finite ι] {X : N.Sub ι}, Tight @𝒜 X → σ (r X) = X :=
    ⟨space T, _, inferInstance, incl T, fun X => T.toClass.retract X, T.toClass.incl_mem, fun x => congrArg (incl T ·) (T.toClass.retract_apply x)⟩
  have m {ι : Type} [Finite ι] {A : N.Sub ι} (a : 𝒜 A) := e (tight_of_member c a)
  have free {ι : Type} [Finite ι] {A : L.Sub ι} (a : 𝒜 (σ A)) : Free A := fun _ _ X d => by
    rw [← σ.rk_eq]; simpa [tens] using t X a (d.imp fun _ => .imp σ.on σ.on)
  obtain ⟨j, u⟩ := σ.exists_lift i fun _ _ X => ⟨_, trivial, m (h.scalar X)⟩
  obtain rfl : σ.comp j = i := SitedFieldEmbedding.ext fun _ _ => u
  have s : Scalars j := ⟨h.packings, fun X => free (h.scalar X)⟩
  have f {ι : Type} [Finite ι] {A : N.Sub ι} (a : 𝒜 A) : Free (r A) := free (by rwa [m a])
  refine ⟨L, _, ‹_›, σ, j, r, rfl, s, t, e, f, fun b => by simpa only [m (b _ _)] using spec_eq s (fun n a => f (b n a)) σ, fun {Ω _ φ} g =>
    ⟨fun a k => ?_, fun a o => g.on (σ.on_iff.1 (by simpa [m a] using o)), fun a => by rw [g.rk_eq (f a), ← σ.rk_eq, m a], fun a b s i => ?_,
      fun a b l => φ.le_comap (σ.le_iff.1 (by simpa [m a, m b]))⟩⟩
  · rw [← g.map_perm]; exact congrArg _ (σ.eq_iff.1 (by simp [m a, m (c.perm_mem a k)]))
  · rw [← g.map_sup (f a) (f b) (free (by simpa [m a, m b])) (free (by simpa [m a, m b]))]; exact congrArg _ (σ.eq_iff.1 (by simp [m a, m b, m s]))

instance spectral : Spectral where
  spec := spec
  mem _ _ k b _ := SubField.sInf_apply.1 (Class.incl_mem _ _) _ ⟨k, b⟩
  on_empty h b := by
    obtain ⟨L, _, _, σ, j, r, -, s, -, -, f, q, -⟩ := exists_submodules h
    rw [q b, label_eq s fun n a => f (b n a)]
    exact stone_on.map.emb σ
  image τ h b _ _ := by
    obtain ⟨L, _, _, σ, j, r, rfl, s, -, e, f, q, -⟩ := exists_submodules h
    have := spec_eq s (fun n a => f (b n a)) (τ.comp σ)
    simp only [SitedFieldEmbedding.comp_apply, e (tight_of_member h.toIsCommutative (b _ _))] at this
    rw [q b]; exact this.symm
  tight h b W := by obtain ⟨L, _, _, σ, j, r, -, -, t, -, -, q, -⟩ := exists_submodules h; rw [q b]; exact t _
  inv {_ _ _ _ _ _ _ _ _ X} h b x := by
    obtain ⟨L, _, _, σ, j, r, -, s, -, e, f, q, -⟩ := exists_submodules h
    rw [q b, label_eq s fun n a => f (b n a), ← e x, Label.inv_image]; exact Label.inv_le_map _ (stone_inv _)
  le h b b' w w' p := by
    obtain ⟨L, _, _, σ, j, r, -, s, -, -, f, q, real⟩ := exists_submodules h
    rw [q b, q b']
    replace b n a := f (b n a); replace b' n a := f (b' n a)
    rw [label_eq s b, label_eq s b', Label.image_apply, Label.image_apply, Label.map_apply _ w, Label.map_apply _ w']
    refine σ.mono (Label.mono _ (measurable_typeAt s b' w') fun x => ?_)
    obtain ⟨Ω, _, _, φ, g, t⟩ := exists_point s x
    rw [Set.mem_preimage, Set.mem_preimage, ← isTypeAt s b x g t, ← isTypeAt s b' x g t]; exact p Ω _ (real g)
  rk_inf_le {_ _ _ _ _ _ _ _ B A A' W ε} h b a a' w p := by
    obtain ⟨L, _, _, σ, j, r, -, s, -, e, f, q, real⟩ := exists_submodules h
    rw [q b]; replace b n a := f (b n a)
    rw [label_eq s b, Label.image_apply, Label.map_apply _ w, ← e (tight_of_member h.toIsCommutative a), ← e (tight_of_member h.toIsCommutative a'),
      ← Hom.map_inf, ← Hom.map_inf, σ.rk_eq, σ.rk_eq, ← sub_sub_cancel (rk (r A) + rk (r A')) ε]
    have sc := isLevelFunctionOf_theta_specFlag (f a) (f a')
    refine rk_inf_le (f a) (f a') (stone_on _) ((Label.mono _ (sc.1 measurableSet_Ici) fun x m => ?_).trans (sc.event _).le)
    obtain ⟨Ω, _, _, φ, g, t⟩ := exists_point s x
    rw [Set.mem_preimage, ← isTypeAt s b x g t] at m
    rw [Set.mem_preimage, Set.mem_Ici]
    linarith [p Ω _ (real g) m, t (f a) (f a'), g.rk_eq (f a), g.rk_eq (f a'), rk_sup_add_inf (φ (r A)) (φ (r A'))]

end GaussianFoundations.Nullstellensatz.Spectrum
