import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.FiniteConditions

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset TensorProduct Local Local.Value
open Jets (rlen)
open Fibre (Fun action)

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ α K : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] {G : Local A} [Ring Λ] [BigLength Λ] {S : Blocks} [Fintype α] [DecidableEq α]
  {X : Variety A} [e : Embedded X S] [b₀ : Jets.Base X] {w : List ℕ} {b : ℕ}

variable (w) in
def raised [Zero K] [One K] (W : Problem S K α) (T : Set (S.Mark × (ℕ → S.Mark))) : Problem (blocks S w) K α :=
  Prod.map (stack · w fun _ => .zero) id '' W ∪ Set.image2 (fun m a => (stack m.1 w m.2, Pi.single a 1)) T .univ

theorem rlen_inf_pi_sub_mem_Icc {M : Type} [AddCommGroup M] [Module Λ M] (N : Submodule Λ (α → M)) {P P' : Submodule Λ M} [FinLen Λ P] [FinLen Λ P'] (l : P ≤ P') :
    rlen Λ ↥(N ⊓ .pi .univ fun _ => P') - rlen Λ ↥(N ⊓ .pi .univ fun _ => P) ∈ Set.Icc 0 (Fintype.card α * (rlen Λ P' - rlen Λ P)) := by
  replace l := Submodule.pi_mono (s := .univ) fun (_ : α) _ => l
  have := exc_inf_inf_le₂ (.pi .univ fun _ => P') (.pi .univ fun _ => P) N
  rw [exc_eq_rlen_sub_rlen_inf, exc_eq_rlen_sub_rlen_inf, inf_eq_right.2 l, inf_eq_right.2 (inf_le_inf_right N l)] at this
  rw [inf_comm N, inf_comm N]
  exact ⟨sub_nonneg.2 (realLength_mono (inf_le_inf_right N l)), by simpa [realLength_pi, mul_sub] using this⟩

section
variable {T P : G.I → Type} [∀ i, Ring (T i)] [∀ i, Algebra A (T i)] [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, Module (T i) (P i)] [∀ i, IsScalarTower A (T i) (P i)]
  {𝔣 : G.Frame} [G.Has 𝔣] {𝒯 : Bounds A T} {E : ∀ i, Submodule A (P i)} (h : IsPiece 𝔣 𝒯 fun i => (E i : Set (P i))) {Q : G.Value Λ}
include h

theorem IsPiece.mem_span {x} : x ∈ (action Q 𝔣).span E ↔ ∃ t ∈ Q.part 𝔣 𝒯 (E ·), (Q.eval · t) = x := by
  obtain ⟨_, ⟨c⟩⟩ := h.coords
  obtain ⟨v, hv, sum⟩ := sum_pure_eval (Λ := Λ) h c
  have k (q : _ → Q) : (Q.eval · (∑ j, Q.pure (v j) (q j))) = ∑ j, (action Q 𝔣).pure (c.vec j) (q j) := by ext; simp only [map_sum, Finset.sum_apply, eval_pure, hv]; rfl
  refine ⟨fun m => ⟨_, sum_mem fun j _ => (pure_mem (N := ⊤) (fun _ _ => id) trivial fun i u => Submodule.subset_span (hv j ▸ c.mem j i u)).2, (k _).trans (Fibre.Action.expand _ c m)⟩, ?_⟩
  rintro ⟨t, m, rfl⟩; rw [← sum Q t m, k]; exact sum_mem fun j _ => Fibre.Action.pure_mem _ (c.mem j) _

theorem IsPiece.sum_eq_zero [Transfer.Rational A] {t} (m : t ∈ Q.part 𝔣 𝒯 (E ·)) {J : Type} [Fintype J] (ω : J → Qbar) (l : J → Cov P 𝔣)
    (z : ∀ᶠ i in G.filter, ∀ u, ∀ f ∈ E i, ∑ j, ω j * algebraMap A _ (l j i u f) = 0) : ∑ j, Q.scalar (ω j) (Q.eval (l j) t) = 0 := by
  obtain ⟨_, v, k, mem, sum⟩ := h.exists_coords
  rw [← sum Q t m]; simp only [map_sum, eval_pure]
  refine sum_comm.trans (Finset.sum_eq_zero fun p _ => ?_)
  have := Transfer.eq_zero_of_pairs (Transfer.sum_mem_pairs 𝔣 ω fun j => pair (l j) (v p).1) (z.mono fun i z => Matrix.ext fun _ u => z u _ (Submodule.span_eq (E i) ▸ mem p i _))
  simpa [Algebra.smul_def, scalar] using congrArg (Q.op · (Q.eval (k p) t)) ((MulOpposite.op_eq_zero_iff _).1 this)

variable (Q) in
theorem IsPiece.rlen_part_eq_mul [FinLen Λ Q] (pos : ∀ i, 0 < Fintype.card (𝔣.w i)) {r} (lim : Tendsto (fun i => (finrank A (E i) / Fintype.card (𝔣.w i) : ℝ)) G.filter (𝓝 r)) :
    rlen Λ (Q.part 𝔣 𝒯 fun i => SetLike.coe (E i)) = r * rlen Λ Q := by
  obtain ⟨β, B, -⟩ := h
  have := (B.finLen (Q := Q) (N := ⊤) (fin := .of_le (moduleLength_submodule_le _)) (fun _ _ => id) (lim.congr fun i => by rw [B.finrank_eq]) pos).2
  rwa [inf_eq_right.2 fun _ _ => (Value.mem_sub (N := ⊤)).2 fun _ => trivial, show rlen Λ (⊤ : Submodule Λ Q) = rlen Λ Q from congrArg _ (moduleLength_congr Submodule.topEquiv)] at this

end

namespace Layout
variable (L : Layout S G) {Q : G.Value Λ}

abbrev tower (w : List ℕ) : Layout (blocks S w) G :=
  { u i := L.u i ∘ fold, pos _ _ := L.pos .., conj := L.conj ∘ fold, frame := L.frame.mul (L.power w), card i := (L.card_power (0 :: w) i).trans (vol_fold ..).symm }

variable {L}

def pulled (l : Cov (fun i => Word X (L.u i) w → X.A) (L.tower w).frame) : Cov (fun _ => (Contract.tower X w).A) (L.tower w).frame := fun i u => l i u ∘ₗ .pi (get X _ w)

theorem mem_mark_tower {t} (h : t ∈ Q.part _ _ fun i => (Contract.tower X w).deg (height X (L.u i) b w)) {y : _ → L.sec X Q} (q : ∀ k l, Q.eval l (y k) = Q.eval (pulled (both k l)) t)
    (m) : t ∈ (L.tower w).mark (Contract.tower X w) Q ⊥ (stack m w fun _ => .zero) ↔ ∀ k, y k ∈ L.mark X Q ⊥ m := by
  have z : Blocks.Mark.zero.turn L.conj = .zero := funext fun _ => by simp [Blocks.Mark.turn, Blocks.Mark.zero]
  simp only [mark, mem_mark, q, turn_stack, z]
  refine ⟨fun H k n ω l z => H n ω _ fun i u x m => .trans ?_ (sum_eq_zero fun r (_ : r ∈ univ) => smul_eq_zero_of_right (k i u.2 (Pi.single r 1)) (z i u.1 _ (get_first (L.pos i) m r))),
    fun H n ω l z => ?_⟩
  · simp only [smul_sum, ← mul_smul_comm]; refine (sum_congr rfl fun j _ => ?_).trans sum_comm
    rw [← mul_sum]; congr 1; clear m
    induction x with
    | add _ _ a b => simp only [map_add, smul_add, sum_add_distrib, a, b]
    | tmul c x => exact (Dual.baseChange_apply_tmul ..).trans ((congrArg (k i u.2 · • c) (pi_eq_sum_univ' _)).trans (by simp [sum_smul, smul_smul, mul_comm]))
  let μ i (j : Fin n) : (Fin n × Index X (L.u i) b → A) →ₗ[A] Dual A X.A := ∑ p, (LinearMap.proj (j, p)).smulRight (dual X _ b p)
  let D i : Submodule A _ := ⟨⟨⟨{c | ∀ x ∈ baseChangeToQbar X (L.u i) (m.turn L.conj), ∑ j, ω j * (μ i j c).baseChange Qbar x = 0}, by simp +contextual [mul_add, sum_add_distrib]⟩, by simp⟩,
    by simp +contextual [← smul_sum]⟩
  have hμ i u (r : Word X (L.u i) w) j x : μ i j (fun p => l p.1 i u (put X _ w r (basis X _ b p.2))) x = l j i u (put X _ w r (X.O.proj (b • e.unit (L.u i)) x)) := by rw [← sum_dual]; simp [μ, mul_comm]
  have mem i u (r : Word X (L.u i) w) : (fun p => l p.1 i u (put X _ w r (basis X _ b p.2))) ∈ D i := fun x m => by
    refine (sum_congr rfl fun j _ => congrArg _ ?_).trans (z i u _ (put_baseChange_mem_markBaseChange (proj_mem_mark X _ _ (b • e.unit (L.u i)) m) r))
    clear m; induction x with | tmul => simp [hμ] | add _ _ a b => simp only [map_add, a, b]
  obtain ⟨C, -, le⟩ := Fibre.exists_card_word X [b]
  obtain ⟨J, _, g, sp⟩ := small_of_card (P := (D ·)) (𝔣 := L.frame) (s := fun _ => .univ) (β := fun _ => .of (Fin _)) (finBasis A <| D ·) (C := n * C) (fun i => by
    grw [L.card, mul_assoc, ← show Fintype.card (Index X (L.u i) b) ≤ C * S.vol (L.u i ·) by simpa using le _ (L.pos i)]
    exact mod_cast (Fintype.card_fin _).trans_le ((D i).finrank_le.trans_eq (by simp))) fun i x _ => (finBasis A (D i)).mem_span x
  choose c hc using fun i u r => (Submodule.mem_span_range_iff_exists_fun A).1 (sp i (a := ⟨_, mem i u r⟩) trivial)
  obtain ⟨_, ⟨d⟩⟩ := L.exists_word X w
  have ev j : ∑ p : J × _, Q.op (G.mat _ fun i u v => (c i u · (p.1, v.1)) ⬝ᵥ d.vec p.2 i v.2) (Q.eval (pulled (both (d.cov p.2) fun i u => μ i j (g i (p.1, u)))) t) = Q.eval (l j) t :=
    eval_rel h _ _ _ <| .of_forall fun i u f m => by
      have k r : l j i u (put X _ w r (get X _ w r f)) = ∑ p, c i u r p * μ i j (g i p) (get X _ w r f) := by
        simpa [hμ, X.O.proj_of_mem ((get_mem X _ w f m).1 r)] using congrArg (fun x : D i => μ i j x (get X _ w r f)) (hc i u r).symm
      conv_rhs => rw [← (get_mem X _ w f m).2, map_sum, sum_congr rfl fun r _ => k r, sum_comm]
      simp only [Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => sum_comm.trans (sum_congr rfl fun v _ => .trans ?_ (congrArg ((c i u · (p, v)) ⬝ᵥ ·) (d.sum i (fun r => μ i j (g i (p, v)) (get X _ w r f)) trivial)))
      simp only [dotProduct_sum, dotProduct_smul]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..
  simp only [← ev, map_sum, scalar_op]
  exact sum_comm.trans (sum_eq_zero fun p _ => (map_sum ..).symm.trans ((congrArg _ (H _ n ω _ fun i u => (g i (p.1, u)).2)).trans (map_zero _)))

variable (L X b w) in
theorem adm_height : ((embedded X w).bounds (L.tower w).u).Adm fun i => (Contract.tower X w).deg (height X (L.u i) b w) :=
  ⟨_, univ.sup (degrees (S := S) b w), fun _ k => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_sup (mem_univ k))) (Nat.cast_nonneg _), fun _ => le_rfl⟩

variable (L X Q) in
theorem finLen_part [FinLen Λ Q] {g : _ → _} (a : (e.bounds L.u).Adm (X.deg <| g ·)) : FinLen Λ (Q.part L.frame (e.bounds L.u) fun i => SetLike.coe (X.deg (g i))) :=
  have ⟨_, B, _, l⟩ := L.isPiece_of X a fun _ => ⟨X.O.proj _, X.O.proj_mem _, fun _ => X.O.proj_of_mem⟩
  have ⟨_, _, _, k⟩ := B.exists_ratio L.card_pos l
  have := (k (Q := Q) (N := ⊤) (z := 0) ⟨fun _ _ => id, by simp, .of_le (moduleLength_submodule_le _)⟩).1
  finLen_of_le (le_inf (fun _ _ => (Value.mem_sub (N := ⊤)).2 fun _ => trivial) le_rfl)

variable (L) in
theorem exists_section {x} (m : x ∈ (action Q (L.frame.mul (L.power w))).span (L.ambient X w b)) (k) : ∃ y ∈ L.top X Q ⊤ b, ∀ l, Q.eval l y = x (both k l) := by
  rw [(L.isPiece_free X w b).mem_span] at m
  obtain ⟨t, m, rfl⟩ := m
  obtain ⟨y, h⟩ := L.exists_slice w Q.toMod Bounds.has_one m k
  exact ⟨y, ⟨Value.mem_sub.2 fun _ => trivial, mem_part.2 fun l z => (h l).1.trans (mem_part.1 m _ fun i u f n =>
    (congrArg (k i u.2) (funext fun j => z i u.1 _ ((congrArg X.deg (L.degree_int X b i)).ge (n j trivial)))).trans (map_zero _))⟩, fun l => (h l).1⟩

variable (L X Q b) in
abbrev solUp (W : Problem (blocks S w) G.Coef α) := ((L.tower w).sec (Contract.tower X w) Q).sol ((L.tower w).mark _ Q ⊥) W
  (Q.part _ _ fun i => (Contract.tower X w).deg (height X (L.u i) b w))

variable {E : Ord X}

local notation "𝕐" => Contract.tower X (Ord.word E)

set_option maxHeartbeats 800000 in
theorem meet_near [Transfer.Rational A] [FinLen Λ Q] (sp : ∀ i, E.Splits (L.u i) b) {T} (le : ∀ᶠ i in G.filter, E.baseChangeToQbar (L.u i) b ≤ Ord.marked X _ _ b (turned L.conj T)) {r}
    (lim : Tendsto (fun i => finrank Qbar (E.baseChangeToQbar (L.u i) b) / S.vol (L.u i ·) ^ (E.word.length + 1)) G.filter (𝓝 r)) (W : Problem S G.Coef α) :
    rlen Λ (L.solUp X b Q (raised E.word W T)) - L.meet X Q (L.sol X Q ⊤ W b) b E ∈
      Set.Icc 0 (Fintype.card α * (rlen Λ (L.solUp X b Q (raised (α := Unit) E.word ∅ T)) - r * rlen Λ Q)) := by
  have pE := L.isPiece_ord sp
  choose F π eq pr using sp
  simp only [eq] at pE
  let get' i : (𝕐).A →ₗ[A] _ := .pi (get X (L.u i) E.word)
  obtain ⟨put', hput⟩ : ∃ f : ∀ i, _ →ₗ[A] (𝕐).A, ∀ i x, f i x = ∑ r, put X (L.u i) E.word r (x r) := ⟨fun i => ∑ r, put X _ _ r ∘ₗ .proj r, fun _ _ => LinearMap.sum_apply ..⟩
  have inv i : LeftInverse (get' i) (put' i) := fun x => funext fun r => by simp [get', hput, get_put]
  have deg i : (F i).map (put' i) ≤ (𝕐).deg (height X (L.u i) b _) := Submodule.map_le_iff_le_comap.2 fun f m =>
    Submodule.mem_comap.2 (hput i f ▸ sum_mem fun r _ => tensorInsert_mem X _ (by simpa using ((eq i).ge m).2 r) ..)
  have pY := (L.tower E.word).isPiece_of 𝕐 (Bounds.mono _ (L.adm_height X _ b) deg) fun i =>
    ⟨put' i ∘ₗ π i ∘ₗ get' i, fun _ => ⟨_, (pr i).1 _, rfl⟩, by rintro _ ⟨f, m, rfl⟩; simp [inv i f, (pr i).2 f m]⟩
  let P := Q.part (L.tower E.word).frame ((embedded X _).bounds (L.tower E.word).u) fun i => SetLike.coe ((F i).map (put' i))
  have top {t} (m : t ∈ P) : t ∈ Q.part _ _ fun i => (𝕐).deg (height X (L.u i) b _) := mem_part.2 fun l z => mem_part.1 m l fun i u f m => z i u f (deg i m)
  have := (L.tower E.word).finLen_part 𝕐 Q (L.adm_height X _ b)
  have len := pY.rlen_part_eq_mul Q (L.tower E.word).card_pos (lim.congr fun i => by
    have := b₀.flat
    have : Module.Finite A (F i) := .of_injective ((put' i).restrict fun f m => deg i ⟨f, m, rfl⟩) fun _ _ q => Subtype.ext ((inv i).injective (Subtype.mk.inj q))
    rw [E.baseChangeToQbar_eq (eq i), LinearEquiv.finrank_map_eq, finrank_baseChange_eq, ((F i).equivMapOfInjective _ (inv i).injective).finrank_eq]
    exact congrArg _ (L.card_power (0 :: E.word) i).symm)
  have sub : P ≤ ⨅ m ∈ T, (L.tower E.word).mark 𝕐 Q ⊥ (stack m.1 _ m.2) := le_iInf₂ fun m k t mt => mem_mark.2 fun n ω l z => pY.sum_eq_zero mt ω l <| le.mono fun i le u => by
    rintro _ ⟨f, mf, rfl⟩
    have := sum_put_mem_tower_stack _ _ _ ((mem_marked.1 (le (Submodule.subset_span ⟨f, (eq i).ge mf, rfl⟩))).2 _ ⟨m, k, rfl⟩)
    refine .trans (sum_congr rfl fun j _ => congrArg _ ?_) (z i u _ ((turn_stack L.conj m.1 E.word m.2).symm ▸ this))
    rw [hput, map_sum, map_sum]; refine .trans ?_ (map_sum ((l j i u).baseChange Qbar) _ univ).symm
    exact sum_congr rfl fun _ _ => Algebra.algebraMap_eq_smul_one _
  have meet : L.meet X Q (L.sol X Q ⊤ W b) b E = rlen Λ ↥(L.solUp X b Q (Prod.map (stack · E.word fun _ => .zero) id '' W) ⊓ .pi .univ fun _ => P) := by
    have key {t : α → _} (m : ∀ a, t a ∈ P) : t ∈ L.solUp X b Q (Prod.map (stack · E.word fun _ => .zero) id '' W) ↔
        (fun a l => Q.eval (pulled l) (t a)) ∈ Fibre.sliced L X Q (L.power E.word) ((L.sol X Q ⊤ W b).map ((Fibre.evals L X Q).compLeft α)) := by
      choose y my ey using fun k a => L.exists_section (Fibre.Action.push_mem (Λ := Λ) _ (f := get') (E' := L.ambient X E.word b)
        (fun i f m r _ => by simpa [whole] using! (get_mem X _ _ f (deg i m)).1 r) (pY.mem_span.2 ⟨_, m a, rfl⟩)) k
      have cond (c : _ × _) := mem_mark_tower (L := L) (X := X) (w := E.word) (b := b) (t := ((L.tower E.word).sec 𝕐 Q).form c.2 t) (y := fun k => (L.sec X Q).form c.2 (y k))
        (Set.mem_of_eq_of_mem (form_apply ((L.tower E.word).sec 𝕐 Q).toValue _) (sum_mem fun a _ => whole_part _ _ (top (m a)))) (fun k l => by
          rw [form_apply, form_apply, map_sum, map_sum]
          exact sum_congr rfl fun a _ => (eval_op ..).trans (.trans (by rw [coefs.shift, coefs.shift, ey]; rfl) (eval_op ..).symm)) c.1
      refine .trans (b := ∀ k, y k ∈ L.sol X Q ⊤ W b) ?_ (.trans (forall_congr' fun k => ?_) (Submodule.mem_iInf _).symm)
      · simp only [Layout.sol, mem_sol, Set.forall_mem_image]
        exact ⟨fun h k => ⟨my k, fun c n => (cond c).1 (h.2 n) k⟩, fun h => ⟨fun a => top (m a), fun c n => (cond c).2 fun k => (h k).2 c n⟩⟩
      · exact ⟨fun h => ⟨_, h, funext₂ (ey k)⟩, fun ⟨s, h, q⟩ => Set.mem_of_eq_of_mem (funext fun a => Tens.ext fun l => (ey ..).trans (congrFun₂ q a l).symm) h⟩
    rw [L.meet_map (fun _ m a => (m.1 a trivial).2) eq (⟨_, pr ·⟩)]
    refine rlen_eq_of_injective_of_image_eq .id (.compLeft (.pi fun l => Q.eval (pulled l)) α) (fun _ _ => id) (fun t m z => funext fun a => Tens.ext fun l => ?_) (fun x ⟨m, sl⟩ => ?_) fun t ⟨s, m⟩ =>
      ⟨_, ⟨fun a k => Fibre.Action.push_mem (Λ := Λ) _ (f := get') (by rintro i _ ⟨f, m, rfl⟩; rwa [inv]) (pY.mem_span.2 ⟨_, m a k, rfl⟩), (key (m · trivial)).1 s⟩, rfl⟩
    · refine (sub_eq_zero.1 (((evalHom (t a)).map_sub l (pulled fun i u => l i u ∘ₗ put' i)).symm.trans (mem_part.1 (m.2 a trivial) _ ?_))).trans ((congrFun₂ z a _).trans (map_zero _).symm)
      rintro i u _ ⟨f, -, rfl⟩; exact sub_eq_zero.2 (congrArg (l i u <| put' i ·) (inv i f).symm)
    choose t mt et using fun a => pY.mem_span.1 (Fibre.Action.push_mem _ (f := put') (fun _ _ => Submodule.mem_map_of_mem) (m a trivial))
    have q : (fun a l => Q.eval (pulled l) (t a)) = x := funext₂ fun a l => (congrFun (et a) _).trans (congrArg (x a) (funext₂ fun i u => LinearMap.ext fun f => congrArg (l i u) (inv i f)))
    exact ⟨t, ⟨(key mt).2 (q ▸ sl), fun a _ => mt a⟩, q⟩
  have raise {α : Type} [Fintype α] [DecidableEq α] (W : Problem S G.Coef α) : L.solUp X b Q (raised E.word W T) = L.solUp X b Q (Prod.map (stack · E.word fun _ => .zero) id '' W) ⊓
      .pi .univ fun _ => (Q.part _ _ fun i => (𝕐).deg (height X (L.u i) b _)) ⊓ ⨅ m ∈ T, (L.tower E.word).mark 𝕐 Q ⊥ (stack m.1 _ m.2) := by
    have f (Q : G.Value Λ) (a : α) t : Q.form (Pi.single a 1) t = t a := by rw [form_apply, sum_eq_single a] <;> simp +contextual
    refine sol_union.trans (congrArg _ (Submodule.ext fun t => mem_sol.trans ?_))
    simp only [Set.forall_mem_image2, f, Submodule.mem_pi, Submodule.mem_inf, Submodule.mem_iInf]
    exact ⟨fun h a k => ⟨h.1 a, fun m n => h.2 m n a k⟩, fun h => ⟨(h · trivial |>.1), fun m n a k => (h a k).2 m n⟩⟩
  have sub := le_inf (fun _ => top) sub
  have := finLen_of_le sub
  rw [meet, ← len, raise, raise, Set.image_empty, inf_eq_right.2 fun t m => mem_sol.2 ⟨fun a => (m a trivial).1, by simp⟩, realLength_pi, Fintype.sum_unique]
  exact rlen_inf_pi_sub_mem_Icc _ sub

end Layout
end GaussianVarieties.Contract
