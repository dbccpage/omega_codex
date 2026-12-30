import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.TameFamilies
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter
variable {K : Lin} [Ranked K] [Scalars K] {P Q ι κ : Type} [Finite ι] [Finite κ] [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [FiniteDimensional ℂ Q]

variable (K P) in
def Fn : Lin := (UltraOn.exists (Ultrafilter.of (generic P)) (Tame K P)).choose

instance : Ranked (Fn K P) := (UltraOn.exists (Ultrafilter.of (generic P)) (Tame K P)).choose_spec.choose

variable (K P) in
def fnLimit : UltraOn (Ultrafilter.of (generic P)) (Tame K P) (Fn K P) := (UltraOn.exists _ (Tame K P)).choose_spec.choose_spec.some

def germ (U : P → K.Sub ι) : (Fn K P).Sub ι := (fnLimit K P).lim U

def _root_.GaussianFoundations.Lin.Sub.at (U : (Fn K P).Sub ι) : P → K.Sub ι := ((fnLimit K P).surjective U).choose

variable (U U' : (Fn K P).Sub ι)

theorem tame_at : Tame K P U.at := ((fnLimit K P).surjective U).choose_spec.1

@[simp] theorem germ_at : germ U.at = U := ((fnLimit K P).surjective U).choose_spec.2

private theorem eq_limit {f : P → ℝ} {r : ℝ} (h : ∃ s, ∀ᶠ x in generic P, f x = s) (t : Tendsto f (Ultrafilter.of (generic P)) (nhds r)) :
    ∀ᶠ x in generic P, f x = r := by
  obtain ⟨s, h⟩ := h
  rwa [tendsto_nhds_unique_of_eventuallyEq t tendsto_const_nhds (Ultrafilter.of_le _ h)]

theorem rk_germ {U : P → K.Sub ι} (h : Tame K P U) : ∀ᶠ x in generic P, rk (U x) = rk (germ U) :=
  eq_limit (Tame.exists_rk h) ((fnLimit K P).tendsto_rk h)

theorem eventually_exc_eq_exc_germ {U U' : P → K.Sub ι} (h : Tame K P U) (h' : Tame K P U') : ∀ᶠ x in generic P, exc (U x) (U' x) = exc (germ U) (germ U') :=
  eq_limit (Tame.exists_eventually_exc_eq₂ h h') ((fnLimit K P).tendsto_excess₂ h h')

theorem germ_le_iff {U U' : P → K.Sub ι} (h : Tame K P U) (h' : Tame K P U') : germ U ≤ germ U' ↔ ∀ᶠ x in generic P, U x ≤ U' x :=
  eventually_const.symm.trans (eventually_congr ((eventually_exc_eq_exc_germ h h').mono fun x e => by rw [← excess_eq_zero₂, ← e, excess_eq_zero₂]))

theorem germ_eq_iff {U U' : P → K.Sub ι} (h : Tame K P U) (h' : Tame K P U') : germ U = germ U' ↔ ∀ᶠ x in generic P, U x = U' x := by
  simp only [le_antisymm_iff, germ_le_iff, h, h', eventually_and]

theorem at_germ {U : P → K.Sub ι} (h : Tame K P U) : ∀ᶠ x in generic P, (germ U).at x = U x := (germ_eq_iff (tame_at _) h).1 (germ_at _)

theorem rk_at : ∀ᶠ x in generic P, rk (U.at x) = rk U := by simpa using rk_germ (tame_at U)

theorem eventually_excess_at_eq : ∀ᶠ x in generic P, exc (U.at x) (U'.at x) = exc U U' := by simpa using eventually_exc_eq_exc_germ (tame_at U) (tame_at U')

theorem dist_at : ∀ᶠ x in generic P, dist (U.at x) (U'.at x) = dist U U' := by
  filter_upwards [eventually_excess_at_eq U U', eventually_excess_at_eq U' U] with x a b using congr($a + $b)

variable {U U'} in
theorem le_iff_at : U ≤ U' ↔ ∀ᶠ x in generic P, U.at x ≤ U'.at x := by simpa using germ_le_iff (tame_at U) (tame_at U')

variable {U U'} in
theorem ext_at (h : ∀ᶠ x in generic P, U.at x = U'.at x) : U = U' := by simpa using (germ_eq_iff (tame_at U) (tame_at U')).2 h

def Takes (u : P → K.Sub ι) : Prop := ∀ᶠ x in generic P, U.at x = u x

theorem takes_at : Takes U U.at := .of_forall fun _ => rfl

namespace Takes
variable {U U'} {u u' : P → K.Sub ι} {V : (Fn K P).Sub κ} {v : P → K.Sub κ} {μ ν : Type} [Finite μ] [Finite ν]

theorem tame (h : Takes U u) : Tame K P u := Tame.congr (tame_at U) h

theorem lim_eq (h : Takes U u) : (fnLimit K P).lim u = U := ((germ_eq_iff (tame_at U) h.tame).2 h).symm.trans (germ_at U)

theorem of_lim (t : Tame K P u) (e : (fnLimit K P).lim u = U) : Takes U u := e ▸ at_germ t

protected theorem ext (h : Takes U u) (h' : Takes U' u') (e : ∀ᶠ x in generic P, u x = u' x) : U = U' :=
  ext_at (by filter_upwards [h, h', e] with x a b e; rw [a, b, e])

protected theorem eq (h : Takes U u) (h' : Takes U' u') (e : ∀ x, u x = u' x) : U = U' := h.ext h' (.of_forall e)

theorem le_iff (h : Takes U u) (h' : Takes U' u') : U ≤ U' ↔ ∀ᶠ x in generic P, u x ≤ u' x := h.lim_eq ▸ h'.lim_eq ▸ germ_le_iff h.tame h'.tame

protected theorem rk (h : Takes U u) : ∀ᶠ x in generic P, rk (u x) = rk U := h.lim_eq ▸ rk_germ h.tame

protected theorem exc (h : Takes U u) (h' : Takes U' u') : ∀ᶠ x in generic P, exc (u x) (u' x) = exc U U' :=
  h.lim_eq ▸ h'.lim_eq ▸ eventually_exc_eq_exc_germ h.tame h'.tame

protected theorem top : Takes (⊤ : (Fn K P).Sub ι) fun _ => ⊤ := of_lim (Tame.const _) (by simp)

protected theorem bot : Takes (⊥ : (Fn K P).Sub ι) fun _ => ⊥ := of_lim (Tame.const _) (by simp)

protected theorem inf (h : Takes U u) (h' : Takes U' u') : Takes (U ⊓ U') fun x => u x ⊓ u' x :=
  of_lim (Tame.inf h.tame h'.tame) (by simp [h.tame, h'.tame, h.lim_eq, h'.lim_eq])

protected theorem sup (h : Takes U u) (h' : Takes U' u') : Takes (U ⊔ U') fun x => u x ⊔ u' x :=
  of_lim (Tame.sup h.tame h'.tame) (by simp [h.tame, h'.tame, h.lim_eq, h'.lim_eq])

protected theorem map (h : Takes U u) (f : Mat ι κ) : Takes (U.map f) fun x => (u x).map f :=
  of_lim ((Tame K P).map h.tame) (by simp [h.tame, h.lim_eq])

protected theorem comap (h : Takes U u) (f : Mat κ ι) : Takes (U.comap f) fun x => (u x).comap f :=
  of_lim ((Tame K P).comap h.tame) (by simp [h.tame, h.lim_eq])

protected theorem inter {U : κ → (Fn K P).Sub ι} {u : κ → P → K.Sub ι} (h : ∀ k, Takes (U k) (u k)) : Takes (inter U) fun x => inter (u · x) :=
  of_lim ((Tame K P).inter fun k => (h k).tame) ((UltraOn.lim_inter _ fun k => (h k).tame).trans (congrArg _ (funext fun k => (h k).lim_eq)))

protected theorem finsetSup {α : Type*} {s : Finset α} {U : α → (Fn K P).Sub ι} {u : α → P → K.Sub ι} (h : ∀ k ∈ s, Takes (U k) (u k)) :
    Takes (s.sup U) fun x => s.sup (u · x) := of_lim ((Tame K P).finsetSup fun k m => (h k m).tame)
  ((UltraOn.lim_finsetSup _ fun k m => (h k m).tame).trans (Finset.sup_congr rfl fun k m => (h k m).lim_eq))

protected theorem pi {U : κ → (Fn K P).Sub ι} {u : κ → P → K.Sub ι} (h : ∀ k, Takes (U k) (u k)) : Takes (.pi U) fun x => .pi (u · x) :=
  .inter fun k => (h k).comap _

protected theorem prod (h : Takes U u) (k : Takes V v) : Takes (U.prod V) fun x => (u x).prod (v x) := (h.comap _).inf (k.comap _)

protected theorem relOfMat (f : Mat ι κ) : Takes (relOfMat f : (Fn K P).Sub _) fun _ => relOfMat f := Takes.bot.comap _

variable {R : (Fn K P).Sub (ι ⊕ κ)} {r : P → K.Sub (ι ⊕ κ)}

protected theorem relImage (h : Takes R r) (k : Takes U u) : Takes (R.relImage U) fun x => (r x).relImage (u x) := ((k.comap _).inf h).map _

protected theorem relPreimage (h : Takes R r) (k : Takes V v) : Takes (R.relPreimage V) fun x => (r x).relPreimage (v x) := ((k.comap _).inf h).map _

protected theorem relComp {S : (Fn K P).Sub (κ ⊕ μ)} {s} (k : Takes S s) (h : Takes R r) : Takes (S.relComp R) fun x => (s x).relComp (r x) :=
  ((h.comap _).inf ((k.comap _).comap _)).map _

protected theorem relProd {S : (Fn K P).Sub (μ ⊕ ν)} {s} (h : Takes R r) (k : Takes S s) : Takes (R.relProd S) fun x => (r x).relProd (s x) :=
  (h.comap _).inf (k.comap _)

end Takes

theorem at_top : ∀ᶠ x in generic P, (⊤ : (Fn K P).Sub ι).at x = ⊤ := Takes.top

theorem at_bot : ∀ᶠ x in generic P, (⊥ : (Fn K P).Sub ι).at x = ⊥ := Takes.bot

theorem at_inf : ∀ᶠ x in generic P, (U ⊓ U').at x = U.at x ⊓ U'.at x := (takes_at U).inf (takes_at U')

theorem at_sup : ∀ᶠ x in generic P, (U ⊔ U').at x = U.at x ⊔ U'.at x := (takes_at U).sup (takes_at U')

theorem at_map (f : Mat ι κ) : ∀ᶠ x in generic P, (U.map f).at x = (U.at x).map f := (takes_at U).map f

theorem at_comap (f : Mat κ ι) : ∀ᶠ x in generic P, (U.comap f).at x = (U.at x).comap f := (takes_at U).comap f

theorem at_prod (V : (Fn K P).Sub κ) : ∀ᶠ x in generic P, (U.prod V).at x = (U.at x).prod (V.at x) := (takes_at U).prod (takes_at V)

theorem at_inter (U : κ → (Fn K P).Sub ι) : ∀ᶠ x in generic P, (inter U).at x = inter fun k => (U k).at x := Takes.inter fun _ => takes_at _

theorem at_pi (U : κ → (Fn K P).Sub ι) : ∀ᶠ x in generic P, (Lin.Sub.pi U).at x = .pi fun k => (U k).at x := Takes.pi fun _ => takes_at _

theorem tendsto_at {U : ℕ → (Fn K P).Sub ι} {V} (t : Tendsto U atTop (nhds V)) : ∀ᶠ x in generic P, Tendsto (fun n => (U n).at x) atTop (nhds (V.at x)) := by
  filter_upwards [eventually_countable_forall.2 fun n => dist_at (U n) V] with x e
  rw [tendsto_iff_dist_tendsto_zero] at t ⊢
  simpa only [e]

instance [Complete K] : Complete (Fn K P) := ⟨Metric.complete_of_cauchySeq_tendsto fun U c => by
  have t : ∀ᶠ x in generic P, Tendsto (fun n => (U n).at x) atTop (nhds (limUnder atTop fun n => (U n).at x)) := by
    filter_upwards [eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun m => dist_at (U n) (U m)] with x e
    exact CauchySeq.tendsto_limUnder (by simpa only [Metric.cauchySeq_iff, e] using c)
  obtain ⟨V, a⟩ : ∃ V : (Fn K P).Sub _, ∀ᶠ x in generic P, V.at x = limUnder atTop fun n => (U n).at x :=
    ⟨_, at_germ (Tame.of_tendsto (fun n => tame_at (U n)) t)⟩
  obtain ⟨x, t, a, e⟩ := (t.and (a.and (eventually_countable_forall.2 fun n => dist_at (U n) V))).exists
  rw [← a] at t
  exact ⟨V, tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 t).congr e)⟩⟩

theorem derived_fn : Derived K (Fn K P) :=
  (Derived.ultra (fun _ => .refl) (ultra _ _)).emb ((fnLimit K P).exists_emb (ultra _ _) (fun _ => .id K) fun _ => trivial).choose

variable (K P) in
def const : Emb K (Fn K P) := (fnLimit K P).limEmb (fun _ => .id K) Tame.const

theorem at_const (X : K.Sub ι) : ∀ᶠ x in generic P, (const K P X).at x = X := at_germ (Tame.const X)

protected theorem Takes.const (X : K.Sub ι) : Takes (const K P X) fun _ => X := at_const X

private theorem takes_comp {φ : Q → P} (d : Differentiable ℂ φ) (s : φ.Surjective) {U : (Fn K P).Sub ι} {u} (h : Takes U u) :
    Takes (germ fun z => U.at (φ z)) fun z => u (φ z) := EventuallyEq.trans (at_germ (Tame.comp (tame_at U) d s)) (tendsto_generic d s h)

def pull (φ : Q → P) (d : Differentiable ℂ φ) (s : φ.Surjective) : Emb (Fn K P) (Fn K Q) where
  toHom := .mk' (fun U => germ fun z => U.at (φ z))
    (fun U V => (takes_comp d s (at_inf U V)).eq ((takes_comp d s (takes_at U)).inf (takes_comp d s (takes_at V))) fun _ => rfl)
    (fun f U => (takes_comp d s (at_map U f)).eq ((takes_comp d s (takes_at U)).map f) fun _ => rfl)
    fun f U => (takes_comp d s (at_comap U f)).eq ((takes_comp d s (takes_at U)).comap f) fun _ => rfl
  rk_eq U := let ⟨_, a, b⟩ := ((takes_comp d s (takes_at U)).rk.and (tendsto_generic d s (rk_at U))).exists; a.symm.trans b

variable {U} in
protected theorem Takes.pull {φ : Q → P} {u} (h : Takes U u) (d s) : Takes (pull φ d s U) fun z => u (φ z) := takes_comp d s h

theorem at_pull {φ : Q → P} (d s) : ∀ᶠ z in generic Q, (pull φ d s U).at z = U.at (φ z) := (takes_at U).pull d s

theorem pull_germ {φ : Q → P} (d s) {U : P → K.Sub ι} (h : Tame K P U) : pull φ d s (germ U) = germ fun z => U (φ z) :=
  (Takes.pull (at_germ h) d s).lim_eq.symm

@[simp] theorem pull_id (d s) : pull id d s U = U := germ_at U

theorem pull_pull {R : Type} [NormedAddCommGroup R] [NormedSpace ℂ R] [FiniteDimensional ℂ R] {φ : Q → P} {ψ : R → Q} (d s d' s') :
    pull ψ d' s' (pull φ d s U) = pull (φ ∘ ψ) (d.comp d') (s.comp s') U := pull_germ d' s' (Tame.comp (tame_at U) d s)

@[simp] theorem pull_const {φ : Q → P} (d s) (X : K.Sub ι) : pull φ d s (const K P X) = const K Q X := pull_germ d s (Tame.const X)

private theorem exists_op (g : entire P) : ∃ T : Op (Fn K P), Takes T.graph fun x => (scalar (g.1 x)).graph := by
  have t : Takes _ fun x => (scalar (g.1 x) : Op K).graph := at_germ <|
    Tame.congr (Tame.graphC (A := fun x => .of fun _ _ => g.1 x) fun _ _ => g.2) (.of_forall fun x => rel_ext (by simp [unit_fun_eq]))
  obtain ⟨T, e⟩ := Op.exists_graph.2 ⟨(t.map .fst).eq .top (by simp), (t.comap .inr).eq .bot (by simp)⟩
  exact ⟨T, e ▸ t⟩

theorem exists_fnOp : ∃ F : entire P →+* Op (Fn K P), ∀ g, Takes (F g).graph fun x => (scalar (g.1 x)).graph := by
  choose F t using exists_op (K := K) (P := P)
  refine ⟨.mk' ⟨⟨F, Op.graph_inj.1 ?_⟩, fun f g => Op.graph_inj.1 ?_⟩ fun f g => Op.graph_inj.1 ?_, t⟩
  · rw [Op.graph_one]; exact (t _).eq (.relOfMat _) (by simp [Op.graph_one])
  · rw [Op.graph_mul]; exact (t _).eq ((t f).relComp (t g)) (by simp [Op.graph_mul])
  · rw [Op.graph_add]; exact (t _).eq (.relComp (.relOfMat _) (((t f).relProd (t g)).relComp (.relOfMat _))) (by simp [Op.graph_add])

variable (K) in
def fnOp : entire P →+* Op (Fn K P) := exists_fnOp.choose

theorem takes_fnOp (g : entire P) : Takes (fnOp K g).graph fun x => (scalar (g.1 x)).graph := exists_fnOp.choose_spec g

theorem takes_matGraph [Fintype ι] [Fintype κ] (G : κ → ι → entire P) :
    Takes (matGraph fun k i => (fnOp K (G k i)).graph) fun x => graphC K (.of fun k i => (G k i).1 x) :=
  .relComp (.relOfMat _) (.inter fun _ => (takes_fnOp _).comap _)

theorem fnOp_mem (g : entire P) {v} (h : v ∈ U) : (fun i => fnOp K g (v i)) ∈ U := by
  classical
  let := Fintype.ofFinite ι
  refine (((takes_matGraph (Matrix.diagonal fun _ => g)).relImage (takes_at U)).le_iff (takes_at U)).2 (.of_forall fun x => ?_)
    (mem_relImage.2 ⟨v, h, (rel_matGraph _).2 (funext fun k => (Fintype.sum_eq_single k fun i n => by simp [n.symm]).trans (by simp))⟩)
  rw [relImage_graphC, mapC_le_iff]
  refine fun v m => (mem_comapC _).2 ?_
  convert SMulMemClass.smul_mem (g.1 x) m
  ext k; rw [matAct_apply, Fintype.sum_eq_single k fun i n => by simp [n.symm]]; simp

theorem isUnit_fnOp {g : entire P} (h : g ≠ 0) : IsUnit (fnOp K g) := by
  have u := (generic_ne_zero g.2 (by simpa using h)).mono fun x n => n.isUnit.map (scalar (L := K))
  simp only [Op.isUnit_iff_bijective, Function.Bijective, ← Op.range_eq_top, ← Op.ker_eq_bot, eventually_and] at u ⊢
  exact ⟨((takes_fnOp g).comap _).ext .bot u.1, ((takes_fnOp g).map _).ext .top u.2⟩

theorem fnOp_pull {φ : Q → P} (d s) (g : entire P) : (fnOp K g).map (pull φ d s).toHom = fnOp K ⟨g.1 ∘ φ, Differentiable.comp g.2 d⟩ :=
  Op.graph_inj.1 ((Op.graph_map ..).trans (((takes_fnOp g).pull d s).eq (takes_fnOp _) fun _ => rfl))

instance : Scalars (Fn K P) := ⟨(fnOp K).comp (algebraMap ℂ _), fun U _ _ => fnOp_mem U _⟩

theorem scalar_const (c : ℂ) : (scalar c).map (const K P).toHom = scalar c :=
  Op.graph_inj.1 ((Op.graph_map ..).trans ((Takes.const _).eq (takes_fnOp _) fun _ => rfl))

theorem scalar_pull {φ : Q → P} (d s) (c : ℂ) : (scalar c).map (pull (K := K) φ d s).toHom = scalar c := fnOp_pull d s _

variable [Fintype ι] [Fintype κ] {A : P → Matrix κ ι ℂ}

def image (A : P → Matrix κ ι ℂ) (U : (Fn K P).Sub ι) : (Fn K P).Sub κ := germ fun x => mapC (A x) (U.at x)

def preimage (A : P → Matrix κ ι ℂ) (U : (Fn K P).Sub κ) : (Fn K P).Sub ι := germ fun x => comapC (A x) (U.at x)

theorem at_image (a : Entire A) : ∀ᶠ x in generic P, (image A U).at x = mapC (A x) (U.at x) := at_germ (Tame.mapC (tame_at U) a)

theorem at_preimage (U : (Fn K P).Sub κ) (a : Entire A) : ∀ᶠ x in generic P, (preimage A U).at x = comapC (A x) (U.at x) :=
  at_germ (Tame.comapC (tame_at U) a)

variable {U} in
protected theorem Takes.image {u} (h : Takes U u) (a : Entire A) : Takes (image A U) fun x => mapC (A x) (u x) := by
  filter_upwards [h, at_image U a] with x h k using h ▸ k

protected theorem Takes.preimage {U : (Fn K P).Sub κ} {u} (h : Takes U u) (a : Entire A) : Takes (preimage A U) fun x => comapC (A x) (u x) := by
  filter_upwards [h, at_preimage U a] with x h k using h ▸ k

theorem mem_image (a : Entire A) {w} : w ∈ image A U ↔ ∃ v ∈ U, (fun k => ∑ i, fnOp K ⟨_, a k i⟩ (v i)) = w := by
  rw [← ((takes_matGraph fun k i => ⟨_, a k i⟩).relImage (takes_at U)).eq (at_image U a) fun _ => relImage_graphC ..]
  simp only [mem_relImage, rel_matGraph]

theorem mem_preimage (U : (Fn K P).Sub κ) (a : Entire A) {v} : v ∈ preimage A U ↔ (fun k => ∑ i, fnOp K ⟨_, a k i⟩ (v i)) ∈ U := by
  rw [← ((takes_matGraph fun k i => ⟨_, a k i⟩).relPreimage (takes_at U)).eq (at_preimage U a) fun _ => relPreimage_graphC ..]
  simp [rel_matGraph]

variable (V V' : (Fn K P).Sub κ) {μ : Type} [Fintype μ] {B : P → Matrix μ κ ℂ}

theorem image_const (A : Matrix κ ι ℂ) : image (fun _ => A) U = mapC A U := by
  ext; simp only [mem_image U (.const A), mem_mapC, funext_iff, matAct_apply]; rfl

theorem preimage_const (A : Matrix κ ι ℂ) : preimage (fun _ => A) V = comapC A V := by
  ext v; rw [mem_preimage V (.const A), mem_comapC, funext (matAct_apply A v)]; rfl

variable {U} in
protected theorem Takes.mapC {u} (h : Takes U u) (A : Matrix κ ι ℂ) : Takes (mapC A U) fun x => mapC A (u x) := image_const U A ▸ h.image (.const A)

variable {V} in
protected theorem Takes.comapC {v} (h : Takes V v) (A : Matrix κ ι ℂ) : Takes (comapC A V) fun x => comapC A (v x) :=
  preimage_const V A ▸ h.preimage (.const A)

theorem const_mapC (A : Matrix κ ι ℂ) (X : K.Sub ι) : const K P (mapC A X) = mapC A (const K P X) :=
  (Takes.const _).eq ((Takes.const X).mapC A) fun _ => rfl

theorem const_comapC (A : Matrix κ ι ℂ) (X : K.Sub κ) : const K P (comapC A X) = comapC A (const K P X) :=
  (Takes.const _).eq ((Takes.const X).comapC A) fun _ => rfl

variable (a : Entire A)
include a

theorem gc_image : GaloisConnection (image (K := K) A) (preimage A) := fun U V => by
  simp only [((takes_at U).image a).le_iff (takes_at V), (takes_at U).le_iff (at_preimage V a), mapC_le_iff]

variable {U V} in
theorem image_le_iff : image A U ≤ V ↔ U ≤ preimage A V := gc_image a U V

variable {U U'} in
theorem image_mono (h : U ≤ U') : image A U ≤ image A U' := (gc_image a).monotone_l h

variable {V V'} in
theorem preimage_mono (h : V ≤ V') : preimage A V ≤ preimage A V' := (gc_image a).monotone_u h

theorem image_sup : image A (U ⊔ U') = image A U ⊔ image A U' := (gc_image a).l_sup

theorem preimage_inf : preimage A (V ⊓ V') = preimage A V ⊓ preimage A V' := (gc_image a).u_inf

theorem image_bot : image A (⊥ : (Fn K P).Sub ι) = ⊥ := (gc_image a).l_bot

theorem preimage_top : preimage A (⊤ : (Fn K P).Sub κ) = ⊤ := (gc_image a).u_top

theorem image_image (b : Entire B) : image B (image A U) = image (fun x => B x * A x) U :=
  (Takes.image (at_image U a) b).eq (at_image U (b.mul a)) fun _ => mapC_mapC ..

theorem preimage_preimage (b : Entire B) (W : (Fn K P).Sub μ) : preimage A (preimage B W) = preimage (fun x => B x * A x) W :=
  (Takes.preimage (at_preimage W b) a).eq (at_preimage W (b.mul a)) fun _ => comapC_comapC ..

theorem image_smul {g : P → ℂ} (d : Differentiable ℂ g) (n : g ≠ 0) : image (fun x => g x • A x) U = image A U :=
  Takes.ext (at_image U (a.smul d)) (at_image U a) ((generic_ne_zero d n).mono fun _ => mapC_smul _ _)

theorem preimage_smul {g : P → ℂ} (d : Differentiable ℂ g) (n : g ≠ 0) : preimage (fun x => g x • A x) V = preimage A V :=
  (gc_image (a.smul d)).u_unique (gc_image a) fun U => image_smul U a d n

theorem image_inf_preimage : image A (U ⊓ preimage A V) = image A U ⊓ V :=
  (((takes_at U).inf (at_preimage V a)).image a).eq (.inf (at_image U a) (takes_at V)) fun _ => mapC_inf_comapC ..

theorem image_preimage : image A (preimage A V) = image A ⊤ ⊓ V := by simpa using image_inf_preimage ⊤ V a

theorem preimage_image : preimage A (image A U) = U ⊔ preimage A ⊥ :=
  (Takes.preimage (at_image U a) a).eq ((takes_at U).sup (Takes.bot.preimage a)) fun _ => comapC_mapC ..

theorem pull_image {φ : Q → P} (d s) : pull φ d s (image A U) = image (fun z => A (φ z)) (pull φ d s U) :=
  (Takes.pull (at_image U a) d s).eq (.image (at_pull U d s) (a.comp d)) fun _ => rfl

theorem pull_preimage {φ : Q → P} (d s) : pull φ d s (preimage A V) = preimage (fun z => A (φ z)) (pull φ d s V) :=
  (Takes.pull (at_preimage V a) d s).eq (.preimage (at_pull V d s) (a.comp d)) fun _ => rfl

theorem rk_image : rk (U ⊓ preimage A ⊥) + rk (image A U) = rk U := by
  obtain ⟨x, p, q, r⟩ := (((takes_at U).inf (Takes.bot.preimage a)).rk.and ((Takes.rk (at_image U a)).and (rk_at U))).exists
  rw [← p, ← q, ← r, rk_inf_comapC_add_rk_mapC]

theorem rk_image_le : rk (image A U) ≤ rk U := by simp [← rk_image U a]

theorem excess_image_eq_excess_preimage₃ : exc (image A U) V = exc U (preimage A V) := by
  obtain ⟨x, p, q⟩ := ((Takes.exc (at_image U a) (takes_at V)).and ((takes_at U).exc (at_preimage V a))).exists
  rw [← p, ← q, excess_mapC_eq_excess_comapC]

theorem excess_image_le₅ : exc (image A U) (image A U') ≤ exc U U' := (excess_image_eq_excess_preimage₃ _ _ a).trans_le (excess_mono₃ le_rfl ((gc_image a).le_u_l _))

theorem excess_preimage_le₅ : exc (preimage A V) (preimage A V') ≤ exc V V' := (excess_image_eq_excess_preimage₃ _ _ a).symm.trans_le (excess_mono₃ ((gc_image a).l_u_le _) le_rfl)

theorem dist_image_le : dist (image A U) (image A U') ≤ dist U U' := add_le_add (excess_image_le₅ _ _ a) (excess_image_le₅ _ _ a)

theorem dist_preimage_le : dist (preimage A V) (preimage A V') ≤ dist V V' := add_le_add (excess_preimage_le₅ _ _ a) (excess_preimage_le₅ _ _ a)

theorem continuous_image : Continuous (image (K := K) A) := (LipschitzWith.mk_one (dist_image_le · · a)).continuous

theorem continuous_preimage : Continuous (preimage (K := K) A) := (LipschitzWith.mk_one (dist_preimage_le · · a)).continuous
