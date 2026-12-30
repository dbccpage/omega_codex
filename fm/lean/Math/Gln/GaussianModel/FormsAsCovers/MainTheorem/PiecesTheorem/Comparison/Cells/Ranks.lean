import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.Hull
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.ChangeOfCharts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.ColumnSpan

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Model Matrix Yoneda Hulls
open Grand.Limit (Divisors)
open Tests.Filtration (value_mem of_mem)
open Fintype (card)

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
variable {K P α β κ : Type} [OpField K] [Divisors P] [Fintype α] [DecidableEq α] [Fintype β] [Fintype κ] [DecidableEq κ] {d : ℕ} {𝕏 : Model P d} {Y : 𝕏.Over} {H : (convex P).Convex}
  {B : Ground} {A : B.Tame tripleUltrafilter} (R : Inner Y H A) (h : B.SplitsAt tripleUltrafilter) {a b c : Deg H} {U : Set Site} {J J₀ : Site ↪ Site} {u : α → Deg H} {v : β → Deg H} {f : α → β → Y.Ring}
  {M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} (UltraPower B.E tripleUltrafilter)ᵐᵒᵖ)} (x : Fin (R.n a) → Op A.L) (X : Matrix (Fin (R.n a)) κ (UltraPower B.E tripleUltrafilter))

local notation "Ω" => UltraPower (Ground.E B) tripleUltrafilter

def farHull (c) : Submodule Ωᵐᵒᵖ (Fin (R.n c) → Ω) := ⨅ (D) (_ : R.KillsHull c X D), perp D

variable (J₀ U) in
structure Folds : Prop where
  off (r c) : Lies (R.site '' .range J₀)ᶜ (X r c)
  on (r) : Lies (R.site '' Uᶜ)ᶜ (A.ι (x r))
  out : ∃ (γ : 𝔖) (Z : Matrix _ κ Ω) (e : κ → κ → h.ring) (o : κ), FormsAsCovers.Hall.IsUnits e ∧ Z.map (R.turn γ) = X ∧ replicateCol Unit (A.ι ∘ x) = Z * replicateCol Unit (e o · |>.1) ∧
    (∀ r c, Lies (R.site '' Uᶜ)ᶜ (Z r c)) ∧ ∀ i j, Lies (B.rows ∪ R.site '' Uᶜ)ᶜ (e i j).1 ∧ ∀ r c, Commute (e i j).1 (Z r c)

variable {R h x X}

theorem range_many (J : Site ↪ Site) : ¬(Set.range J).Countable := fun k => Set.not_countable_univ (by simpa using k.preimage J.injective)

omit [DecidableEq κ] in
theorem IsHull.img {E} (k : R.IsHull (h := h) c X E) : Mx.img (E.map h.ring.subtype) = R.farHull X c :=
  le_antisymm (le_iInf₂ fun D e => img_le_perp.2 ((k.2 D).2 e)) (le_img fun D z => iInf₂_le D ((k.2 D).1 z))

omit [DecidableEq κ] in
theorem one_farHull (p : Cvx c.1) {w} (m : w ∈ R.farHull X c) : R.farMat c c 1 *ᵥ w = w := by
  suffices (1 - R.farMat c c 1) *ᵥ w = 0 by rwa [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm] at this
  refine funext fun i => mem_perp.1 (iInf₂_le (f := fun D _ => perp D) _ ⟨∅, Set.countable_empty, fun s j _ => congrFun (show (1 - R.farMat c c 1) * (R.farMat a c s * X) = 0 from ?_) i⟩ m)
  rw [Matrix.sub_mul, ← Matrix.mul_assoc (R.farMat c c 1), ← Matrix.map_mul, R.mul j (.one p)]; simp

omit [DecidableEq κ] in
theorem img_le_farHull (p : Cvx a.1) (e : R.farMat a a 1 * X = X) : Mx.img X ≤ R.farHull X a := le_iInf₂ fun _ ⟨_, _, k⟩ => img_le_perp.2 (e ▸ k (.one p) (.of_fixed smul_one))

omit [DecidableEq κ] in
variable (R X) in
theorem exists_turn {T : Set Site} (room : ¬Tᶜ.Countable) (few : U.Countable) (le : U ⊆ Tᶜ) : ∃ g : 𝔖, (∀ t ∈ U, g t = t) ∧ ∀ r c, Lies (R.site '' T)ᶜ (R.turn g (X r c)) := by
  obtain ⟨V, count, off⟩ := R.exists_off X
  obtain ⟨f, inj⟩ := Set.countable_iff_exists_injOn.1 (count.mono (Set.sdiff_subset (t := U)))
  have inf : (Tᶜ \ U).Infinite := fun fin => room (fin.countable.of_sdiff few)
  obtain ⟨g, fix, into⟩ := Hulls.exists_perm few (count.mono Set.sdiff_subset) ((Subtype.val_injective.comp inf.natEmbedding.injective).comp_injOn inj)
    fun t m => ⟨m.2, (inf.natEmbedding _ (f t)).2.2⟩
  refine ⟨g, fix, fun r c => ((off (g ⁻¹' T) (fun t m k => (em (t ∈ U)).elim (fun u => le u (fix t u ▸ m)) fun u => (inf.natEmbedding _ (f t)).2.1
    (Set.mem_of_eq_of_mem (s := T) (into t ⟨k, u⟩).symm m)) r c).image _).mono ?_⟩
  rintro _ ⟨t, no, rfl⟩ ⟨w, m, e⟩
  exact no ⟨g⁻¹ w, by simpa, (g.viaEmbedding R.site).injective ((g.viaEmbedding_apply ..).trans (by simpa))⟩

theorem joined_mul (E : ∀ i, Matrix (Fin (R.n (u i))) (Fin (R.n (u i))) h.ring) :
    R.joined J h u v f ⬝ blockDiagonal' E = of fun r c => (R.acts h J (u c.1) (v r.1) (f c.1 r.1) ⬝ E c.1) r.2 c.2 := Matrix.ext fun _ ⟨i, _⟩ =>
  (Fintype.sum_sigma _).trans ((Fintype.sum_eq_single i fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n]).trans (by simp [joined, mul_apply]))

theorem spanRank_eq (few : U.Countable) (on : ∀ r, Lies (R.site '' Uᶜ)ᶜ (A.ι (x r))) (joins : ∀ i j, Joins (u i) (v j) fun _ => f i j) {E}
    (k : ∀ i, R.IsHull (h := h) (u i) (replicateCol Unit (A.ι ∘ x)) (E i)) :
    R.spanRank U x u v (fun j i _ => moveHom J (f i j)) = Mx.rk ((R.joined J h u v f ⬝ blockDiagonal' E).map h.ring.subtype) := by
  obtain ⟨G, -, e⟩ := exists_img (⨆ p : {p : α × _ // Joins a (u p.1) p.2 ∧ Lies Uᶜ p.2},
    Mx.img (replicateCol Unit fun r : Σ r, Fin (R.n (v r)) => (R.act a (v r.1) ((fun _ => moveHom J (f p.1.1 r.1)) * p.1.2) *ᵥ x) r.2))
  refine (spans_iff.2 e).rk.symm.trans ((rk_ring A.ι.toRingHom G).symm.trans (((spans_iff.2 e).map _).rk.trans (Spans.rk fun D => ?_).symm))
  rw [Matrix.map_mul, ← vecMul_vecMul, vecMul_blocks, Subtype.forall, Prod.forall]
  refine forall_congr' fun i => ((k i).2 _).trans ((killsHull_iff (cocountable few) fun r _ => on r).trans (forall_congr' fun s => ?_))
  dsimp only; rw [and_imp]
  refine forall₂_congr fun j _ => Eq.congr_left ?_
  refine (vecMul_vecMul D (((R.joined J h u v f).map h.ring.subtype).submatrix id (⟨i, ·⟩)) _).trans (congrArg _ (Matrix.ext fun r _ => ?_))
  refine .trans ?_ (A.ι.toRingHom.map_mulVec (R.act a (v r.1) ((fun _ => moveHom J (f i r.1)) * s)) x r.2).symm
  refine congrFun₂ (show (R.acts h J (u i) (v r.1) (f i r.1)).map h.ring.subtype * (R.farMat a (u i) s * replicateCol Unit (A.ι ∘ x)) =
    R.farMat a (v r.1) ((fun _ => moveHom J (f i r.1)) * s) * replicateCol Unit (A.ι ∘ x) from ?_) r.2 ()
  rw [acts_val (joins ..), ← Matrix.mul_assoc, ← Matrix.map_mul, R.mul j (joins_move (joins ..) J)]

theorem mass_swept (few : U.Countable) (on : ∀ r, Lies (R.site '' Uᶜ)ᶜ (A.ι (x r))) {E} (k : R.IsHull (h := h) c (replicateCol Unit (A.ι ∘ x)) E) :
    mass (R.swept U x c) = Mx.rk (E.map h.ring.subtype) := by
  obtain ⟨G, -, e⟩ := exists_img (⨆ s : {s : I → Y.Ring // Joins a c s ∧ Lies Uᶜ s}, Mx.img (R.act a c s.1 * replicateCol Unit x))
  have : R.swept U x c = ⨆ s : {s : I → Y.Ring // Joins a c s ∧ Lies Uᶜ s}, Mx.img (R.act a c s.1 * replicateCol Unit x) := by
    rw [swept, Set.image_eq_range, Submodule.span_range_eq_iSup]
    refine iSup_congr fun s => SetLike.ext fun v => Submodule.mem_span_singleton.trans ⟨fun ⟨w, e⟩ => ⟨fun _ => w.unop, .trans ?_ e⟩, fun ⟨w, e⟩ => ⟨.op (w ()), .trans ?_ e⟩⟩ <;>
      ext <;> simp [mulVec, dotProduct, mul_apply]
  rw [this, ← (spans_iff.2 e).rk, ← rk_ring A.ι.toRingHom G, ((spans_iff.2 e).map A.ι.toRingHom).rk]
  refine (Spans.rk fun D => ?_).symm
  simp only [k.2, Matrix.map_mul, Subtype.forall, and_imp]; exact killsHull_iff (cocountable few) fun r _ => on r

namespace Folds
variable (F : R.Folds h U J₀ x X)
include F

theorem rk_eq (ψ : h.ring →+* K) (same : ∀ g, ∃ φ : K →+* K, ψ ∘ R.turnLocal h g = φ ∘ ψ) (fresh : .range J ⊆ Uᶜ) (joins : ∀ i j, Joins (u i) (v j) fun _ => f i j) {E}
    (k : ∀ i, R.IsHull (h := h) (u i) X (E i)) {p : Matrix _ (Σ i, Fin (R.n (u i))) h.ring} (idem : p * p = p)
    (y : ∀ D, D ᵥ* p.map h.ring.subtype = 0 ↔ ∀ i, R.KillsHull (u i) (replicateCol Unit (A.ι ∘ x)) (D ⟨i, ·⟩)) :
    card κ * Mx.rk ((R.joined J h u v f ⬝ p).map ψ) = Mx.rk ((R.joined J₀ h u v f ⬝ blockDiagonal' E).map ψ) := by
  obtain ⟨γ, Z, e, o, units, rfl, eq, on, off⟩ := F.out
  choose G hull using fun i => R.exists_isHull (u i) Z h
  exact (rk_folded ψ units.mul units.sum o (fun i j => (off i j).1.mono (by gcongr)) (off · · |>.2) joins hull idem (eq ▸ y)).trans
    (rk_moved ψ same joins (fun r c => (on r c).mono (by gcongr)) F.off hull k)

theorem mass_eq (few : U.Countable) (fresh : .range J ⊆ Uᶜ) (p : Cvx c.1) : card κ * mass (R.swept U x c) = mass (R.farHull X c) := by
  obtain ⟨⟨E, k⟩, G, l⟩ := And.intro (R.exists_isHull c X h) (R.exists_isHull c (replicateCol Unit (A.ι ∘ x)) h)
  have one {κ : Type} [Fintype κ] {X : Matrix _ κ Ω} {E} (k : R.IsHull (a := a) (h := h) c X E) (J) :
      Mx.rk ((R.joined J h (fun _ : Unit => c) (fun _ : Unit => c) 1 ⬝ blockDiagonal' fun _ : Unit => E).map h.ring.subtype) = Mx.rk (E.map h.ring.subtype) := by
    have : R.acts h J c c 1 * E = E := Matrix.map_injective h.ring.subtype_injective <| ext_iff_mulVec.2 fun w => by
      beta_reduce; rw [Matrix.map_mul, acts_val (s := 1) (.one p), _root_.map_one, ← mulVec_mulVec]; exact one_farHull p (k.img.le ⟨w, rfl⟩)
    refine .trans (congrArg _ (Matrix.ext fun r c => ?_)) ((rk_blocks fun _ : Unit => E.map h.ring.subtype).trans (Fintype.sum_unique _))
    simp [joined_mul, this, blockDiagonal'_apply]
  rw [mass_swept few F.on l, ← k.img, mass_img, ← one k J₀, ← one l J]
  exact F.rk_eq _ (fun g => ⟨R.turn g, rfl⟩) fresh (fun _ _ => .one p) (fun _ => k) (by rw [← blockDiagonal'_mul, l.1]) fun D => by simp only [vecMul_blocks, l.2]

end Folds

def _root_.FormsAsCovers.Summit.Prime.Strong.Chart.IsOver {n} {S : Strong.Acts h.ring Y n} (C : Strong.Chart S h.ring.subtype M) (e : K →+* Ω) (Z : Generic.Part M) : Prop :=
  ∀ ⦃c : Deg H⦄ (p : Cvx c.1), ∃ G : Matrix (Fin (n c)) (Fin (n c)) K, Mx.img (G.map e) = Rk.closure ((Z.row c).map (C.ι p))

theorem exists_low {γ δ : Type} {e : K →+* Ω} {X : Matrix γ δ Ω} (m : ∀ r c, X r c ∈ e.range) : ∃ G : Matrix γ δ K, G.map e = X := ⟨of (m · · |>.choose), Matrix.ext (m · · |>.choose_spec)⟩

variable (C : Strong.Chart (R.acts h J₀) h.ring.subtype M)

omit [DecidableEq κ] in
theorem isOver_of (full : C.IsFull) {Z : Generic.Part M} (mem : ∀ {c : Deg H} (p : Cvx c.1), ∃ (b : ℕ → Deg H) (s : ℕ → _), (∀ w, Joins c (b w) (s w)) ∧
      ∀ v, v ∈ Z.row c ↔ ∃ w, R.farMat c (b w) (s w) *ᵥ C.ι p v ∈ R.farHull X _) (e : K →+* Ω) (low : ∀ r c, X r c ∈ e.range)
    (acts : ∀ {a b s}, Joins a b s → ∀ r c, R.farMat a b s r c ∈ e.range) : C.IsOver e Z := fun c p => by
  obtain ⟨⟨b, s, joins, mem⟩, U, few, off⟩ := And.intro (mem p) (R.exists_off X)
  obtain ⟨X, rfl⟩ := exists_low low
  choose S val using fun {a b s} (j : Joins a b s) => exists_low (acts j)
  have kernel (w) : ∃ G : Matrix _ (Fin (R.n c)) K, ∀ v, v ∈ Mx.img (G.map e) ↔ R.farMat c c 1 *ᵥ v = v ∧ R.farMat c (b w) (s w) *ᵥ v ∈ R.farHull (X.map e) _ := by
    obtain ⟨⟨G, idem, spans⟩, E, hull⟩ := And.intro (exists_img (⨆ t : {t : I → Y.Ring // Joins a (b w) t ∧ Lies Uᶜ t}, Mx.img (S t.2.1 * X))) (R.exists_isHull (b w) (X.map e) h)
    have same (D) : D ᵥ* G.map e = 0 ↔ D ᵥ* E.map h.ring.subtype = 0 := ((spans_iff.2 spans).map e D).trans <| by
      simp only [hull.2, Matrix.map_mul, val, Subtype.forall, and_imp]; exact (killsHull_iff (cocountable few) (off _ le_rfl)).symm
    obtain ⟨T, eq⟩ : ∃ T, T = fromRows (S (.one p) - 1) ((G - 1) * S (joins w)) := ⟨_, rfl⟩
    obtain ⟨t, reg, -⟩ := Mx.regular T
    refine ⟨1 - t * T, fun v => .trans (b := T.map e *ᵥ v = 0) ⟨?_, fun z => ⟨v, show _ *ᵥ v = v by simp [Matrix.map_sub, sub_mulVec, ← mulVec_mulVec, z]⟩⟩ ?_⟩
    · rintro ⟨v, rfl⟩; change T.map e *ᵥ (1 - t * T).map e *ᵥ v = 0
      rw [mulVec_mulVec, ← Matrix.map_mul (f := e), Matrix.mul_sub, ← Matrix.mul_assoc, reg]; simp
    rw [← hull.img, le_antisymm (le_img fun D z => img_le_perp.2 ((same D).1 z)) (le_img fun D z => img_le_perp.2 ((same D).2 z)), mem_proj (p := G.map e) (by rw [← Matrix.map_mul, idem]), eq,
      fromRows_map, fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
    simp [Matrix.map_sub, sub_mulVec, ← mulVec_mulVec, val, sub_eq_zero]
  choose G kernel using kernel
  obtain ⟨E, -, spans⟩ := exists_img (⨆ w, Mx.img (G w))
  have one : (R.acts h J₀ c c 1).map h.ring.subtype = R.farMat c c 1 := (acts_val (s := 1) (.one p)).trans (congrArg _ (funext fun _ => _root_.map_one _))
  refine ⟨E, (spans_iff.1 ((spans_iff.2 spans).map e)).trans (congrArg _ (le_antisymm (iSup_le fun w v m => ?_) ?_))⟩
  · obtain ⟨⟨x, y⟩, z, k⟩ := And.intro ((kernel w v).1 m) (full p v)
    rw [one, x] at k; exact ⟨z, (mem z).2 ⟨w, k ▸ y⟩, k⟩
  rintro _ ⟨v, m, rfl⟩
  obtain ⟨w, k⟩ := (mem v).1 m
  exact Submodule.mem_iSup_of_mem w ((kernel w _).2 ⟨by rw [← one, eq_comm]; simpa [M.act_one] using C.comm p p (x := 1) (by simpa using SetLike.one_mem_graded (Y.all.deg H)) v, k⟩)

omit [DecidableEq κ] in
theorem exists_part (full : C.IsFull) (off : ∀ r c, Lies (R.site '' .range J₀)ᶜ (X r c)) (Φ : Strong.Pole Y.all H) (pole : Φ.Inverts M) :
    ∃ Z : Generic.Part M, Strong.Shuts Φ Z ∧ (∀ {K : Type} [OpField K] (e : K →+* Ω), (∀ r c, X r c ∈ e.range) →
      (∀ {a b s}, Joins a b s → ∀ r c, R.farMat a b s r c ∈ e.range) → C.IsOver e Z) ∧ ∀ {c : Deg H} (p : Cvx c.1), R.farHull X c ≤ (Z.row c).map (C.ι p) ∧
      ((∀ w : ℕ, mass (R.farHull X (c + w • Φ.g)) ≤ mass (R.farHull X c)) → (Z.row c).map (C.ι p) = R.farHull X c) := by
  have keeps {b c : Deg H} {s} (p : Cvx b.1) (q : Cvx c.1) (m : s ∈ Y.all.sec ↑(c - b)) (w) (k : w ∈ R.farHull X b) : (R.acts h J₀ b c s).map h.ring.subtype *ᵥ w ∈ R.farHull X c := by
    simp only [farHull, Submodule.mem_iInf, mem_perp, dotProduct_mulVec, acts_val ⟨p, q, fun _ => m⟩] at k ⊢
    exact fun D e => k _ (KillsHull.step e (range_many J₀) off (joins_move ⟨p, q, fun _ => m⟩ J₀) (lies_moved ..))
  refine ⟨_, Φ.shuts_saturation (C.part (R.farHull X)), isOver_of C full fun {c} p => ?_, fun {c} p => ?_⟩
  · have q (w : ℕ) : Cvx (c + w • Φ.g).1 := p.add ((convex P).Convex.nsmul_mem Φ.cvx w)
    have j (w : ℕ) : Joins c (c + w • Φ.g) fun _ : I => (Φ.y ^ w).1 := ⟨p, q w, fun _ => Φ.sec_pow c w⟩
    refine ⟨_, _, fun w => joins_move (j w) J₀, fun v => (Φ.mem_row_saturation_iff _).trans (exists_congr fun w => ?_)⟩
    rw [C.row_part _ keeps (q w), Submodule.mem_comap, Strong.Pole.step, C.comm p (q w) (of_mem ..), Tests.Filtration.value_of (Φ.sec_pow c w), acts_val (j w)]
  have row : ((C.part (R.farHull X)).row c).map (C.ι p) = R.farHull X c := (congrArg _ (C.row_part _ keeps p)).trans <| Submodule.map_comap_eq_self fun w m => by
    have := full p w; rwa [acts_val (s := 1) (.one p), _root_.map_one, ← Pi.one_def, one_farHull p m] at this
  refine ⟨row.ge.trans (Submodule.map_mono fun _ m => Filter.Eventually.of_forall fun _ => Generic.Part.keeps _ (of_mem ..) m), fun le =>
    (congrArg _ (Φ.row_saturation_eq _ fun w z m => ?_)).trans row⟩
  have q : Cvx (c + w • Φ.g).1 := p.add ((convex P).Convex.nsmul_mem Φ.cvx w)
  obtain ⟨V, back⟩ : ∃ V : Matrix _ _ Ω, ∀ z, V *ᵥ (R.acts h J₀ c (c + w • Φ.g) (Φ.y ^ w).1).map h.ring.subtype *ᵥ C.ι p z = C.ι p z := by
    have one (z) : (R.acts h J₀ c c 1).map h.ring.subtype *ᵥ C.ι p z = C.ι p z := by
      rw [eq_comm]; simpa [M.act_one] using C.comm p p (x := 1) (by simpa using SetLike.one_mem_graded (Y.all.deg H)) z
    have step := C.comm p q (of_mem (c + w • Φ.g - c) (Φ.y ^ w).1)
    rw [Tests.Filtration.value_of (Φ.sec_pow c w)] at step
    generalize (R.acts h J₀ c (c + w • Φ.g) (Φ.y ^ w).1).map h.ring.subtype = T at step
    obtain ⟨V, reg, -⟩ := Mx.regular (T * (R.acts h J₀ c c 1).map h.ring.subtype)
    refine ⟨(R.acts h J₀ c c 1).map h.ring.subtype * V, fun z => ?_⟩
    obtain ⟨t, e⟩ := full p (V *ᵥ T *ᵥ C.ι p z)
    rw [← mulVec_mulVec, ← e]
    exact congrArg _ ((pole c w).1 (C.inj q ((step t).trans (.trans (by rw [e]; simpa only [← mulVec_mulVec, one] using congrArg (· *ᵥ C.ι p z) reg) (step z).symm))))
  rw [C.row_part _ keeps q, Submodule.mem_comap, Strong.Pole.step, C.comm p q (of_mem ..), Tests.Filtration.value_of (Φ.sec_pow c w)] at m
  rw [C.row_part _ keeps p, Submodule.mem_comap, ← back z]
  simp only [farHull, Submodule.mem_iInf, mem_perp, dotProduct_mulVec _ V]
  refine fun D e => mem_perp.1 (le_perp (N := (R.farHull X c).map (Mx.lin ((R.acts h J₀ c _ (Φ.y ^ w).1).map h.ring.subtype))) (Set.image_subset_iff.2 (keeps p q (Φ.sec_pow c w)))
    ((le w).trans (le_trans (mass_mono fun t k => ?_) ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (mass_map (Mx.lin V) _).le))) (Set.image_subset_iff.2 fun t k => mem_perp.2 ?_) m) <;> obtain ⟨t, -, rfl⟩ := row.ge k
  exacts [⟨_, ⟨_, k, rfl⟩, back t⟩, (dotProduct_mulVec ..).symm.trans ((congrArg _ (back t)).trans (mem_perp.1 (iInf₂_le (f := fun D _ => perp D) D e k)))]

omit [DecidableEq κ] in
theorem isHull_proj {Z : Generic.Part M} (p : Cvx c.1) (e : (Z.row c).map (C.ι p) = R.farHull X c) : R.IsHull (h := h) c X (C.proj h.matrices Z p) :=
  let ⟨E, k⟩ := R.exists_isHull c X h
  ⟨(C.proj_spec _ Z p).1, fun D => by rw [← img_le_perp, (C.proj_spec _ Z p).2, closure_le_perp, e, ← k.img, img_le_perp, k.2]⟩

theorem Rk_fibre (Z : Generic.Part M) (p : ∀ i, Cvx (u i).1) (q : ∀ j, Cvx (v j).1) {s : α → β → _} (m : ∀ i j, s i j ∈ Y.all.deg H (v j - u i)) :
    letI T := R.joined J₀ h u v (Y.all.value <| s · ·) ⬝ blockDiagonal' fun i => C.proj h.matrices Z (p i)
    Rk (Generic.matrix (Z.mod ⊥) u v s).range ⊥ = .ofReal (Mx.rk (T.map h.ring.subtype)) ∧ ∀ {K : Type} [OpField K] (ρ : Strong.Rep K h.ring) {V} (D : Strong.Chart (R.acts h J₀) ρ.ψ V),
      D.IsFull → ρ.bot = ⊥ → ρ.top = ⊤ → Rk (Generic.matrix ((C.special h.matrices ρ D Z).mod ⊥) u v s).range ⊥ = .ofReal (Mx.rk (T.map ρ.ψ)) := by
  have zero {K : Type} [OpField K] {ρ : Strong.Rep K h.ring} (e : ρ.bot = ⊥) (n) : ρ.fixed (n := n) 0 = ⊥ := bot_unique fun w k => by
    simpa [e, funext_iff] using (ρ.mem_fixed.1 k).2
  have rank {K : Type} [OpField K] {ρ : Strong.Rep K h.ring} (x : ρ.bot = ⊥) (y : ρ.top = ⊤) {γ δ : Type} [Fintype γ] [Fintype δ] {S T : Matrix γ δ h.ring} (e : S = T) :
      ρ.rank S = .ofReal (Mx.rk (T.map ρ.ψ)) := by
    rw [Strong.Rep.rank, x, y, e, Strong.power, Strong.power, Submodule.pi_top, Submodule.pi_univ_bot, Submodule.map_top]; exact Mx.Rk_img _
  refine ⟨(C.rank_eq Z ⊥ p q m (F := fun _ => 0) (fun i => (C.proj_spec h.matrices Z (p i)).1) (fun i => C.fixed_eq _ Z (p i)) fun j => (zero rfl _).trans
    (((congrArg _ (Submodule.map_bot _)).trans (bot_unique (QuaternionForms.saturated_bot (Rk.closure_self _)))).symm)).trans (rank rfl rfl (by simp [joined_mul])), fun ρ V D full x y => ?_⟩
  have low (j) : (⊥ : Generic.Part V).row (v j) = (ρ.fixed 0).comap (D.ι (q j)) := by rw [zero x]; exact (LinearMap.ker_eq_bot.2 (D.inj _)).symm
  rw [rank_mod _ _ u v m]
  simp only [fun i => C.row_special h.matrices ρ D (X := Z) (p i), low]
  rw [D.Rk_eq p q m]
  refine (ρ.Rk_big (fun j i => R.acts h J₀ (u i) (v j) (Y.all.value (s i j))) (E := fun i => C.proj h.matrices Z (p i)) (fun _ => 0) (fun _ => Submodule.map_comap_le ..) fun i w k => ?_).trans
    (rank x y (by simp [joined_mul]))
  rw [Submodule.map_comap_eq]
  exact Submodule.mem_inf.2 ⟨by rw [C.one_proj, Matrix.map_mul, ← mulVec_mulVec]; exact full (p i) _, ρ.self_fixed (C.proj_spec _ Z (p i)).1 k⟩

end FormsAsCovers.Summit.Prime.Inner
