import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.Spans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.GenericModule

noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Model Matrix Yoneda Hulls
open Grand.Limit (Divisors)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
variable {K P α β κ : Type} [OpField K] [Divisors P] [Fintype α] [Fintype β] [Fintype κ] {d : ℕ} {𝕏 : Model P d} {Y : 𝕏.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter}
  (R : Inner Y H A) {a b c : Deg H} {T U : Set Site} {J J₀ : Site ↪ Site} {s : I → Y.Ring}

local notation "Ω" => UltraPower (Ground.E B) tripleUltrafilter

abbrev farMat (a b) (s : I → Y.Ring) : Matrix (Fin (R.n b)) (Fin (R.n a)) Ω := (R.act a b s).map A.ι

def turn (g : 𝔖) : Ω →+* Ω := MulSemiringAction.toRingHom 𝔖 _ (g.viaEmbedding R.site)

theorem turn_turn (g k : 𝔖) (x) : R.turn g (R.turn k x) = R.turn (g * k) x := (smul_smul ..).trans (congrArg (· • x) ((Equiv.Perm.viaEmbeddingHom R.site).map_mul g k).symm)

theorem turn_inv (g : 𝔖) (x) : R.turn g⁻¹ (R.turn g x) = x :=
  (congrArg (· • _) ((Equiv.Perm.viaEmbeddingHom R.site).map_inv g)).trans (inv_smul_smul (g.viaEmbedding R.site) x)

theorem farMat_smul (j : Joins a b s) (g : 𝔖) : R.farMat a b (g • s) = (R.farMat a b s).map (R.turn g) := Matrix.ext fun r c =>
  (congrArg A.ι (congrFun₂ (R.smul j (fun t m => g.viaEmbedding_apply_of_notMem _ t (R.range_site.le · m)) (g.viaEmbedding_apply R.site)) r c)).trans (map_smul A.ι ..)

theorem farMat_lies (j : Joins a b s) (l : Lies T s) (r c) : Lies (B.rows ∪ R.site '' T) (R.farMat a b s r c) := by
  obtain ⟨V, le, few, on⟩ := l.exists_countable
  refine A.ι.lies_iff.2 ⟨_, Set.union_subset_union_right _ (Set.image_mono le), (B.countable.mono Set.subset_union_left).union (few.image _), fun g fix => ?_⟩
  obtain ⟨k, e⟩ := R.exists_perm (fix · <| .inl ·)
  exact congrFun₂ ((R.smul j (fix · <| .inl ·) e).symm.trans (congrArg _ (on.fixed fun t m => R.site.injective ((e t).symm.trans (fix _ (.inr ⟨t, m, rfl⟩)))))) r c

theorem joins_smul (j : Joins a b s) (g : 𝔖) : Joins a b (g • s) := ⟨j.1, j.2, fun q => Y.hasSwaps.copy g (j.mem q)⟩

omit [Fintype α] [Fintype β] in
theorem exists_sites [Finite α] [Finite β] {X : Matrix α β Ω} (off : ∀ r c, Lies (R.site '' T)ᶜ (X r c)) :
    ∃ U : Set Site, U.Countable ∧ U ⊆ Tᶜ ∧ ∀ g : 𝔖, (∀ t ∈ U, g t = t) → X.map (R.turn g) = X := by
  choose V le few on using fun p : α × β => (off p.1 p.2).exists_countable
  refine ⟨_, (Set.countable_iUnion few).preimage R.site.injective, fun t m k => Set.iUnion_subset le m ⟨t, k, rfl⟩, fun g e => Matrix.ext fun r c => (on (r, c)).fixed fun t m => ?_⟩
  obtain ⟨t, rfl⟩ | no := em (t ∈ Set.range R.site)
  exacts [(g.viaEmbedding_apply ..).trans (congrArg _ (e t (Set.mem_iUnion_of_mem _ m))), g.viaEmbedding_apply_of_notMem _ t no]

variable {X : Matrix (Fin (R.n a)) κ (UltraPower B.E tripleUltrafilter)}

variable (X T c) in
def Avoids (D : Fin (R.n c) → Ω) : Prop := ∀ ⦃s⦄, Joins a c s → Lies T s → D ᵥ* (R.farMat a c s * X) = 0

variable (X c) in
def KillsHull (D : Fin (R.n c) → Ω) : Prop := ∃ V : Set Site, V.Countable ∧ R.Avoids c Vᶜ X D

variable {R} {D : Fin (R.n c) → UltraPower B.E tripleUltrafilter}

theorem Avoids.spread (h : R.Avoids c T X D) (inf : T.Infinite) (le : T ⊆ U) (off : ∀ r c, Lies (R.site '' U)ᶜ (X r c)) : R.Avoids c U X D := fun s j l => by
  let N (T) := ⨆ s : {s : I → Y.Ring // Joins a c s ∧ Lies T s}, Mx.img (R.farMat a c s.1 * X)
  have mem {T s} (j : Joins a c s) (l : Lies T s) : Mx.img (R.farMat a c s * X) ≤ N T := le_iSup_of_le ⟨s, j, l⟩ le_rfl
  refine img_le_perp.1 ((mem j l).trans (le_perp (N := N T) (iSup_le fun s => mem s.2.1 (s.2.2.mono le)) (Hulls.mass_le fun F => ?_) (iSup_le fun s => img_le_perp.2 (h s.2.1 s.2.2))))
  obtain ⟨W, few, out, fixed⟩ := R.exists_sites off
  choose V sub count on using fun s : F => s.1.2.2.exists_countable
  obtain ⟨f, inj⟩ := Set.countable_iff_exists_injOn.1 (Set.countable_iUnion count)
  obtain ⟨g, fix, into⟩ := Hulls.exists_perm few (Set.countable_iUnion count) ((Subtype.val_injective.comp inf.natEmbedding.injective).comp_injOn inj)
    fun t m => ⟨(out · (Set.iUnion_subset sub m)), (out · (le (Subtype.prop _)))⟩
  refine ⟨R.turn g, fun s m => ?_⟩
  rw [Matrix.map_mul, fixed g fix, ← R.farMat_smul s.2.1]
  exact mem (joins_smul s.2.1 g) (((on ⟨s, m⟩).image g).mono (Set.image_subset_iff.2 fun t k => Set.mem_of_eq_of_mem (s := T) (into t (Set.mem_iUnion_of_mem _ k)) (Subtype.prop _)))

theorem killsHull_iff (many : ¬T.Countable) (off : ∀ r c, Lies (R.site '' T)ᶜ (X r c)) : R.KillsHull c X D ↔ R.Avoids c T X D := by
  refine ⟨fun ⟨V, few, h⟩ => Avoids.spread (T := T \ V) (fun _ j l => h j (l.mono fun _ => And.right)) (fun fin => many (fin.countable.of_sdiff few)) Set.sdiff_subset off, fun h => ?_⟩
  choose V le few on using fun p : _ × κ => (off p.1 p.2).exists_countable
  exact ⟨_, (Set.countable_iUnion few).preimage R.site.injective, h.spread (many ·.countable) (fun t k m => Set.iUnion_subset le m ⟨t, k, rfl⟩)
    fun r c => (on (r, c)).mono fun _ m ⟨_, no, e⟩ => no (Set.mem_iUnion_of_mem _ (e ▸ m))⟩

theorem KillsHull.turn (h : R.KillsHull c X D) (g : 𝔖) : R.KillsHull c (X.map (R.turn g)) (R.turn g ∘ D) := let ⟨V, few, h⟩ := h
  ⟨g '' V, few.image g, fun s j l => funext fun k => by
    rw [← smul_inv_smul g s, R.farMat_smul (joins_smul j _), ← Matrix.map_mul, ← RingHom.map_vecMul,
      h (joins_smul j _) ((l.image g⁻¹).mono (Set.image_subset_iff.2 fun t no m => no ⟨_, m, g.apply_symm_apply t⟩))]; exact map_zero _⟩

theorem lies_times {t} : Lies T s → Lies T t → Lies T (s * t)
  | ⟨_, a, b, c⟩, ⟨_, x, y, z⟩ => ⟨_, Set.union_subset a x, b.union y, fun g e => by rw [smul_mul', c g (e · <| .inl ·), z g (e · <| .inr ·)]⟩

theorem KillsHull.step (h : R.KillsHull c X D) (many : ¬T.Countable) (off : ∀ r c, Lies (R.site '' T)ᶜ (X r c)) (j : Joins b c s) (l : Lies T s) : R.KillsHull b X (D ᵥ* R.farMat b c s) :=
  (killsHull_iff many off).2 fun t k o => by rw [vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.map_mul, R.mul k j]; exact (killsHull_iff many off).1 h (j.mul k) (lies_times l o)

variable {h : B.SplitsAt tripleUltrafilter}

variable (R X c) in
def IsHull (E : Matrix (Fin (R.n c)) (Fin (R.n c)) h.ring) : Prop := E * E = E ∧ ∀ D, D ᵥ* E.map h.ring.subtype = 0 ↔ R.KillsHull c X D

theorem cocountable (few : U.Countable) : ¬Uᶜ.Countable := fun k => Set.not_countable_univ (Set.union_compl_self U ▸ few.union k)

variable (R) in
omit [Fintype α] [Fintype β] in
theorem exists_off [Finite α] [Finite β] (X : Matrix α β Ω) : ∃ U₀ : Set Site, U₀.Countable ∧ ∀ T ⊆ U₀ᶜ, ∀ r c, Lies (R.site '' T)ᶜ (X r c) :=
  let ⟨_, few, on⟩ := exists_lies fun r c => X r c
  ⟨_, few.preimage R.site.injective, fun _ le r c => ((on.apply r).apply c).mono fun _ m ⟨_, k, e⟩ => le k (Set.mem_preimage.2 (e ▸ m))⟩

variable (R X c h) in
theorem exists_isHull : ∃ E, R.IsHull (h := h) c X E := by
  obtain ⟨U, few, off⟩ := R.exists_off X
  obtain ⟨E, idem, e⟩ := h.matrices (⨆ s : {s : I → Y.Ring // Joins a c s ∧ Lies Uᶜ s}, Mx.img (R.farMat a c s.1 * X))
  exact ⟨E, idem, fun D => (spans_iff.2 e D).trans (.trans (b := R.Avoids c Uᶜ X D) (by simp [Avoids]) (killsHull_iff (cocountable few) (off _ le_rfl)).symm)⟩

variable (R h) in
def turnLocal (g : 𝔖) : h.ring →+* h.ring := (R.turn g).restrict _ _ fun _ m => h.mem_ring.2 ((h.mem_ring.1 m).smul _)

theorem IsHull.turn {E} (k : R.IsHull (h := h) c X E) (g : 𝔖) : R.IsHull c (X.map (R.turn g)) (E.map (R.turnLocal h g)) := ⟨by rw [← Matrix.map_mul, k.1], fun D => by
  obtain ⟨D, rfl⟩ : ∃ D', R.turn g ∘ D' = D := ⟨R.turn g⁻¹ ∘ D, funext fun _ => R.turn_inv g⁻¹ _⟩
  refine .trans (funext_iff.trans (.trans (forall_congr' fun i => ((R.turn g).map_vecMul (E.map h.ring.subtype) D i).symm.congr_left.trans
    (map_eq_zero_iff _ (Function.LeftInverse.injective (R.turn_inv g)))) funext_iff.symm)) ((k.2 D).trans ⟨(·.turn g), fun e => ?_⟩)
  simpa [Function.comp_def, turn_inv] using e.turn g⁻¹⟩

variable (R h J) in
def joined (a : α → Deg H) (b : β → Deg H) (s : α → β → Y.Ring) : Matrix (Σ j, Fin (R.n (b j))) (Σ i, Fin (R.n (a i))) h.ring :=
  of fun u v => R.acts h J (a v.1) (b u.1) (s v.1 u.1) u.2 v.2

theorem joins_move {s : Y.Ring} (j : Joins a b fun _ => s) (J) : Joins a b fun _ : I => moveHom J s := ⟨j.1, j.2, fun _ => move_mem J (j.mem 0)⟩

theorem lies_moved (J : Site ↪ Site) (s : Y.Ring) : Lies (.range J) fun _ : I => moveHom J s := 
  ((lies_move J (Nominal.lies s)).mono (Set.image_subset_range ..)).of fun _ e => funext fun _ => e

theorem acts_val {s : Y.Ring} (j : Joins a b fun _ => s) : (R.acts h J a b s).map h.ring.subtype = R.farMat a b fun _ => moveHom J s := R.gives h J j.1 j.2 (j.mem 0)

variable [DecidableEq α] {u : α → Deg H} {v : β → Deg H} {f : α → β → Y.Ring} (ψ : h.ring →+* K)

theorem vecMul_blocks {k : α → ℕ} (E : ∀ i, Matrix (Fin (k i)) (Fin (k i)) h.ring) (D) :
    D ᵥ* (blockDiagonal' E).map h.ring.subtype = 0 ↔ ∀ i, (D ⟨i, ·⟩) ᵥ* (E i).map h.ring.subtype = 0 := by
  simp only [funext_iff, Sigma.forall]
  refine forall₂_congr fun i c => Eq.congr_left ((Fintype.sum_sigma _).trans ((Fintype.sum_eq_single i fun _ n => ?_).trans ?_))
  exacts [by simp [blockDiagonal'_apply_ne _ _ _ n], by simp [vecMul, dotProduct]]

theorem rk_moved (same : ∀ g, ∃ φ : K →+* K, ψ ∘ R.turnLocal h g = φ ∘ ψ) (joins : ∀ i j, Joins (u i) (v j) fun _ => f i j) {γ : 𝔖} (off : ∀ r c, Lies (R.site '' .range J)ᶜ (X r c))
    (off' : ∀ r c, Lies (R.site '' .range J₀)ᶜ (R.turn γ (X r c))) {E E'} (x : ∀ i, R.IsHull (h := h) (u i) X (E i)) (y : ∀ i, R.IsHull (h := h) (u i) (X.map (R.turn γ)) (E' i)) :
    Mx.rk ((R.joined J h u v f ⬝ blockDiagonal' E).map ψ) = Mx.rk ((R.joined J₀ h u v f ⬝ blockDiagonal' E').map ψ) := by
  obtain ⟨U, few, out, fixed⟩ := R.exists_sites (X := X) (T := .range J ∪ γ ⁻¹' .range J₀) fun r c => ((off r c).inter
    ((inv_smul_smul (γ.viaEmbedding R.site) (X r c)) ▸ (off' r c).image (γ.viaEmbedding R.site)⁻¹)).mono <| by
      rintro _ ⟨a, t, b, rfl⟩ ⟨w, m | m, e⟩
      exacts [a ⟨w, m, e⟩, b ⟨γ w, m, (γ.viaEmbedding_apply ..).symm.trans (Equiv.Perm.eq_inv_iff_eq.1 e)⟩]
  obtain ⟨V, count, on⟩ := exists_lies f
  have inv := Function.leftInverse_invFun J.injective
  obtain ⟨g, fix, into⟩ := Hulls.exists_perm few (count.image J) (f := fun t => γ⁻¹ (J₀ (Function.invFun J t))) (by rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩; simp [inv _])
    (Set.forall_mem_image.2 fun t _ => ⟨(out · (.inl ⟨t, rfl⟩)), (out · (.inr ⟨_, (γ.apply_symm_apply _).symm⟩))⟩)
  replace x (i) := (x i).turn (γ * g)
  rw [show X.map (R.turn (γ * g)) = X.map (R.turn γ) from Matrix.ext fun r c => (R.turn_turn ..).symm.trans (congrArg _ (congrFun₂ (fixed g fix) r c))] at x
  obtain ⟨φ, e⟩ := same (γ * g)
  rw [← rk_ring φ, Matrix.map_map, ← e, ← Matrix.map_map, Matrix.map_mul, blockDiagonal'_map _ _ (map_zero _),
    show (R.joined J h u v f).map (R.turnLocal h (γ * g)) = R.joined J₀ h u v f from Matrix.ext fun r c => Subtype.ext ?_]
  · exact rk_congr ψ _ (by simp only [← blockDiagonal'_mul, (x _).1]) (by simp only [← blockDiagonal'_mul, (y _).1]) fun D => by simp only [vecMul_blocks, (x _).2, (y _).2]
  obtain ⟨k, ek⟩ := Site.exists_extend count J.injective.injOn
  have l := (on.apply c.1).apply r.1
  have : ((γ * g) • fun _ : I => moveHom J (f c.1 r.1)) = fun _ => moveHom J₀ (f c.1 r.1) := funext fun _ =>
    ((congrArg _ (move_eq J l ek)).trans (smul_smul ..)).trans (move_eq J₀ l fun t m => by simp [ek t m, into _ ⟨t, m, rfl⟩, inv _]).symm
  exact congrFun₂ (((congrArg (Matrix.map · (R.turn (γ * g))) (acts_val (joins c.1 r.1))).trans (R.farMat_smul (joins_move (joins ..) J) _).symm).trans
    ((congrArg _ this).trans (acts_val (h := h) (joins ..)).symm)) r.2 c.2

theorem rk_folded [DecidableEq κ] {e : κ → κ → h.ring} (mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0) (sum : ∑ i, e i i = 1) (o : κ)
    (off : ∀ i j, Lies (B.rows ∪ R.site '' .range J)ᶜ (e i j).1) (comm : ∀ i j r c, Commute (e i j).1 (X r c)) (joins : ∀ i j, Joins (u i) (v j) fun _ => f i j) {E}
    (x : ∀ i, R.IsHull (h := h) (u i) X (E i)) {p : Matrix _ (Σ i, Fin (R.n (u i))) h.ring} (idem : p * p = p)
    (y : ∀ D, D ᵥ* p.map h.ring.subtype = 0 ↔ ∀ i, R.KillsHull (u i) (X * replicateCol Unit (e o · |>.1)) (D ⟨i, ·⟩)) :
    Fintype.card κ * Mx.rk ((R.joined J h u v f ⬝ p).map ψ) = Mx.rk ((R.joined J h u v f ⬝ blockDiagonal' E).map ψ) := by
  obtain ⟨U, few, out⟩ := R.exists_off (of (e · · |>.1))
  have pass {c s} (j : Joins a c s) (l : Lies Uᶜ s) (D : _ → Ω) (i k w) : ((D · * e i k) ᵥ* (R.farMat a c s * X)) w = (D ᵥ* (R.farMat a c s * X)) w * e i k :=
    have swap (r) : Commute (e i k).1 ((R.farMat a c s * X) r w) := .sum_right .univ _ _ fun t _ => .mul_right
      (Apart.commute ⟨_, R.farMat_lies j l r t, ((off i k).inter (out _ le_rfl i k)).mono fun _ m => not_or.2 ⟨(m.1 <| .inl ·), m.2⟩⟩).symm (comm i k t w)
    (Finset.sum_congr rfl fun r _ => (swap r).right_comm (D r)).trans (Finset.sum_mul .univ ..).symm
  have move {c β γ} [Fintype β] [Fintype γ] {X : Matrix _ β Ω} {X' : Matrix _ γ Ω} {D D'}
      (k : ∀ ⦃s⦄, Joins a c s → Lies Uᶜ s → D ᵥ* (R.farMat a c s * X) = 0 → D' ᵥ* (R.farMat a c s * X') = 0) : R.KillsHull c X D → R.KillsHull c X' D' := fun ⟨V, count, z⟩ =>
    ⟨_, few.union count, fun s j l => k j (l.mono fun _ => mt .inl) (z j (l.mono fun _ => mt .inr))⟩
  have key (i k D) : D ᵥ* (e i k • blockDiagonal' E).map h.ring.subtype = 0 ↔ ∀ w, R.KillsHull (u w) X (D ⟨w, ·⟩ * e i k) :=
    .trans (Eq.congr_left (funext fun _ => Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm)) ((vecMul_blocks E (D · * e i k)).trans (forall_congr' fun _ => (x _).2 _))
  have keeps (i k) : blockDiagonal' E * (e i k • blockDiagonal' E) = e i k • blockDiagonal' E := mul_eq_of (by simp only [← blockDiagonal'_mul, (x _).1]) fun D z =>
    (key i k D).2 fun w => move (fun s j l z => funext fun _ => by rw [pass j l, z]; exact zero_mul _) (((x w).2 _).1 ((vecMul_blocks E D).1 z w))
  rw [← rk_corner ψ mul sum (fun i k r c => Subtype.ext (Apart.commute ⟨_, (congrArg (Lies _) (congrFun₂ (acts_val (joins c.1 r.1)) r.2 c.2)).mpr
    (R.farMat_lies (joins_move (joins ..) J) (lies_moved ..) ..), off i k⟩).eq.symm) keeps o]
  refine congrArg _ (rk_congr ψ _ idem (by rw [Matrix.smul_mul, keeps, smul_smul, mul]; simp) fun D => (y D).trans (.trans (forall_congr' fun w => ?_) (key o o D).symm))
  replace mul (i j k l) : (e i j).1 * e k l = if j = k then (e i l).1 else 0 := (congrArg Subtype.val (mul i j k l)).trans (apply_ite ..)
  refine ⟨move fun s j l z => funext fun t => ?_, move fun s j l z => funext fun _ => ?_⟩
  · rw [← Matrix.mul_assoc, ← vecMul_vecMul] at z
    rw [pass j l]; generalize (D ⟨w, ·⟩) ᵥ* (R.farMat a (u w) s * X) = F at z
    simpa [vecMul, dotProduct, Finset.sum_mul, mul_assoc, mul] using congr($z () * (e t o).1)
  rw [← Matrix.mul_assoc, ← vecMul_vecMul]
  exact Finset.sum_eq_zero fun t _ => by simpa [mul_assoc, mul] using congrArg (· * (e o t).1) ((pass j l ..).symm.trans (congrFun z t))

end FormsAsCovers.Summit.Prime.Inner
