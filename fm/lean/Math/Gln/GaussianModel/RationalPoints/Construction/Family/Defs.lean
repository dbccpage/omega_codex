import Gln.GaussianModel.RationalPoints.Construction.Family.Basic
import Gln.GaussianModel.RationalPoints.Scalars.InheritedScalars

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub
variable {k : Type} [Field k] [Ground k] [Uncountable k] {X X' X'' : Type} [Variety k X] [Variety k X'] [Variety k X''] {ι κ α : Type} [Finite ι]
  [Finite κ] [Finite α] {L L' : Lin} [Ranked L] [Module k L.M] [Linear k L] [Ranked L'] [Module k L'.M] [Linear k L'] {F G : X → L.Sub ι}

omit [Ground k] [Uncountable k] [Ranked L] [Module k L.M] [Linear k L] [Finite ι] [Finite κ] in
private theorem exists_coe (x : ι → Germ (general X) L.M) : ∃ y : X → ι → L.M, x = fun i => ↑(y · i) :=
  ⟨fun p i => (x i).out p, funext fun _ => (Quotient.out_eq _).symm⟩

def germs {ι : Type} (F : X → L.Sub ι) : AddSubgroup (ι → Germ (general X) L.M) where
  carrier := {x | ∃ y : X → ι → L.M, x = (fun i => ↑(y · i)) ∧ ∀ᶠ p in general X, y p ∈ F p}
  zero_mem' := ⟨0, rfl, .of_forall fun _ => zero_mem _⟩
  add_mem' := by rintro _ _ ⟨x, rfl, h⟩ ⟨y, rfl, h'⟩; exact ⟨x + y, rfl, by filter_upwards [h, h'] with _ using add_mem⟩
  neg_mem' := by rintro _ ⟨x, rfl, h⟩; exact ⟨-x, rfl, h.mono fun _ => neg_mem⟩

section
omit [Ground k] [Uncountable k] [Ranked L] [Module k L.M] [Linear k L]

private theorem coe_eq {x y : X → ι → L.M} :
    (fun i => (↑(x · i) : Germ (general X) L.M)) = (fun i => ↑(y · i)) ↔ ∀ᶠ p in general X, x p = y p := by
  simp [funext_iff, EventuallyEq]

private theorem mem_germs {y : X → ι → L.M} : (fun i => ↑(y · i)) ∈ germs F ↔ ∀ᶠ p in general X, y p ∈ F p :=
  ⟨fun ⟨_, e, h⟩ => by filter_upwards [coe_eq.1 e, h] with _ e h using e ▸ h, fun h => ⟨y, rfl, h⟩⟩

omit [Finite ι] [Finite κ] in
private theorem app_coe (f : Mat ι κ) (y : X → ι → L.M) :
    f.app (fun i => (↑(y · i) : Germ (general X) L.M)) = fun a => ↑(fun p => f.app (y p) a) := by
  ext a
  refine (f.app_natural (Germ.coeAddHom (general X)) (fun i p => y p i) a).trans (congrArg _ (funext fun p => ?_))
  exact (f.app_natural (Pi.evalAddMonoidHom (fun _ => L.M) p) (fun i p => y p i) a).symm

private theorem germs_le : germs F ≤ germs G ↔ ∀ᶠ p in general X, F p ≤ G p := by
  refine ⟨fun h => ?_, fun h _ ⟨y, e, m⟩ => ⟨y, e, by filter_upwards [h, m] with _ h m using h m⟩⟩
  have (p : X) : ∃ y ∈ F p, y ∈ G p → F p ≤ G p := by
    by_cases l : F p ≤ G p
    exacts [⟨0, zero_mem _, fun _ => l⟩, (SetLike.not_le_iff_exists.1 l).imp (by tauto)]
  choose y m l using this
  exact (mem_germs.1 (h (mem_germs.2 (.of_forall m)))).mono l

private theorem germs_inf : germs F ⊓ germs G = germs fun p => F p ⊓ G p := by
  ext x; obtain ⟨y, rfl⟩ := exists_coe x; simp only [AddSubgroup.mem_inf, mem_germs, Lin.Sub.mem_inf, eventually_and]

private theorem germs_comap (f : Mat κ ι) : (germs F).comap f.app = germs fun p => (F p).comap f := by
  ext x; obtain ⟨y, rfl⟩ := exists_coe x; rw [AddSubgroup.mem_comap, app_coe, mem_germs, mem_germs]; rfl

private theorem germs_map (f : Mat ι κ) : (germs F).map f.app = germs fun p => (F p).map f := by
  ext x; constructor
  · rintro ⟨_, ⟨y, rfl, m⟩, rfl⟩; exact ⟨_, app_coe f y, m.mono fun _ m => ⟨_, m, rfl⟩⟩
  · rintro ⟨y, rfl, m⟩
    obtain ⟨z, h⟩ := Filter.skolem.1 m
    exact ⟨_, ⟨z, rfl, h.mono fun _ => And.left⟩, (app_coe f z).trans (coe_eq.2 (h.mono fun _ => And.right))⟩

end

variable (L X) in
def Fam : Lin where
  M := Germ (general X) L.M
  IsSub {ι} A := ∀ [Finite ι], ∃ F : X → L.Sub ι, IsFamily F ∧ A = germs F
  top := ⟨_, .const ⊤, by ext x; obtain ⟨y, rfl⟩ := exists_coe x; simp [mem_germs]⟩
  inf h h' _ := let ⟨_, a, e⟩ := h; let ⟨_, b, e'⟩ := h'; ⟨_, a.inf b, by rw [e, e', germs_inf]⟩
  map f _ h _ := let ⟨_, a, e⟩ := h; ⟨_, a.map f, by rw [e, germs_map]⟩
  comap f _ h _ := let ⟨_, a, e⟩ := h; ⟨_, a.comap f, by rw [e, germs_comap]⟩

@[irreducible] def _root_.GaussianFoundations.Lin.Sub.fibre (Y : (Fam X L).Sub ι) : X → L.Sub ι := Y.isSub.choose

namespace Fam
variable (Y Y' : (Fam X L).Sub ι)

theorem isFamily : IsFamily Y.fibre := by unfold fibre; exact Y.isSub.choose_spec.1
private theorem group_eq : Y.group = germs Y.fibre := by unfold fibre; exact Y.isSub.choose_spec.2

open Classical in
@[irreducible] def of (F : X → L.Sub ι) : (Fam X L).Sub ι := if h : IsFamily F then ⟨germs F, ⟨F, h, rfl⟩⟩ else ⊥

variable {Y Y'}

private theorem fibre_eq (h : Y.group = germs F) : ∀ᶠ p in general X, Y.fibre p = F p :=
  have e := (group_eq Y).symm.trans h; EventuallyLE.antisymm (germs_le.1 e.le) (germs_le.1 e.ge)

theorem fibre_of (h : IsFamily F) : ∀ᶠ p in general X, (of F).fibre p = F p := fibre_eq (by rw [of, dite_eq_left h])

theorem le_iff : Y ≤ Y' ↔ ∀ᶠ p in general X, Y.fibre p ≤ Y'.fibre p := by rw [← germs_le, ← group_eq, ← group_eq]; rfl
theorem eq_iff : Y = Y' ↔ ∀ᶠ p in general X, Y.fibre p = Y'.fibre p := by simp only [le_antisymm_iff, le_iff, eventually_and]

variable (Y Y')

theorem fibre_inf : ∀ᶠ p in general X, (Y ⊓ Y').fibre p = Y.fibre p ⊓ Y'.fibre p := fibre_eq (by rw [← germs_inf, ← group_eq, ← group_eq]; rfl)
theorem fibre_map (f : Mat ι κ) : ∀ᶠ p in general X, (Y.map f).fibre p = (Y.fibre p).map f := fibre_eq (by rw [← germs_map, ← group_eq]; rfl)
theorem fibre_comap (f : Mat κ ι) : ∀ᶠ p in general X, (Y.comap f).fibre p = (Y.fibre p).comap f := fibre_eq (by rw [← germs_comap, ← group_eq]; rfl)

variable (X L ι) in
theorem fibre_top : ∀ᶠ p in general X, (⊤ : (Fam X L).Sub ι).fibre p = ⊤ := by
  filter_upwards [le_iff.1 (le_top (a := of fun _ : X => (⊤ : L.Sub ι))), fibre_of (X := X) (.const (⊤ : L.Sub ι))] with p l e; simpa [e] using l

variable (X L ι) in
theorem fibre_bot : ∀ᶠ p in general X, (⊥ : (Fam X L).Sub ι).fibre p = ⊥ := by
  filter_upwards [le_iff.1 (bot_le (a := of fun _ : X => (⊥ : L.Sub ι))), fibre_of (X := X) (.const (⊥ : L.Sub ι))] with p l e; simpa [e] using l

instance : Ranked (Fam X L) := .of (fun Y => generalFibreRank Y.fibre)
  (by obtain ⟨p, a, b⟩ := ((fibre_top X Unit L).and (isFamily (⊤ : (Fam X L).Sub Unit)).rk_eq).exists; simp [← b, a])
  (fun {_ κ _ _} f Y => eventually_const (f := general X).1 <| by
    filter_upwards [(isFamily Y).rk_eq, (isFamily (Y ⊓ ker f)).rk_eq, (isFamily (Y.map f)).rk_eq, fibre_inf Y (ker f), fibre_map Y f,
      fibre_comap (X := X) (L := L) ⊥ f, fibre_bot X κ L] with p a b c d e g h
    rw [← a, ← b, ← c, d, e, g, h, rk_exact])
  fun {_ _ Y Y'} l => lt_of_not_ge fun n => l.ne <| eq_iff.2 <| by
    filter_upwards [(isFamily Y).rk_eq, (isFamily Y').rk_eq, le_iff.1 l.le] with p a b l using eq_of_le_of_rk_le l (by rwa [a, b])

theorem fibre_rk : ∀ᶠ p in general X, rk (Y.fibre p) = rk Y := (isFamily Y).rk_eq.mono fun _ h => h.trans (by classical exact (dite_eq_left (t := fun _ => generalFibreRank Y.fibre) (e := fun _ => 0) ‹Finite ι›).symm)

instance : Module k (Fam X L).M := inferInstanceAs (Module k (Germ (general X) L.M))

private theorem isGraph (a : k) : IsGraph (of fun _ : X => scalar L a) (a • ·) := fun x => by
  obtain ⟨y, rfl⟩ := exists_coe x
  rw [of, dite_eq_left (.const _)]
  exact mem_germs.trans ((eventually_congr (.of_forall fun _ => mem_scalar)).trans Germ.coe_eq.symm)

instance instLinear : Linear k (Fam X L) where
  graph a := ⟨_, isGraph a⟩
  smul_mem a Y x h := by
    obtain ⟨y, rfl, m⟩ := (group_eq Y).le h
    exact (group_eq Y).ge ⟨a • y, rfl, m.mono fun _ => smul_mem _ a⟩

theorem fibre_prod (Y' : (Fam X L).Sub κ) : ∀ᶠ p in general X, (Y.prod Y').fibre p = (Y.fibre p).prod (Y'.fibre p) := by
  filter_upwards [fibre_inf (Y.comap .fst) (Y'.comap .snd), fibre_comap Y (.fst (κ := κ)), fibre_comap Y' (.snd (ι := ι))] with p a b c
  rw [Lin.Sub.prod, a, b, c]; rfl

theorem fibre_sup : ∀ᶠ p in general X, (Y ⊔ Y').fibre p = Y.fibre p ⊔ Y'.fibre p := by
  filter_upwards [fibre_prod Y Y', fibre_map (Y.prod Y') (.fst + .snd)] with p a b; simp only [Lin.Sub.sup_eq_map, a, b]

theorem fibre_finsetInf {β : Type*} (s : Finset β) (Y : β → (Fam X L).Sub ι) : ∀ᶠ p in general X, (s.inf Y).fibre p = s.inf fun b => (Y b).fibre p := by
  induction s using Finset.cons_induction with
  | empty => exact fibre_top ..
  | cons b s _ ih => filter_upwards [ih, fibre_inf (Y b) (s.inf Y)] with p a b; simp [a, b]

theorem fibre_finsetSup {β : Type*} (s : Finset β) (Y : β → (Fam X L).Sub ι) : ∀ᶠ p in general X, (s.sup Y).fibre p = s.sup fun b => (Y b).fibre p := by
  induction s using Finset.cons_induction with
  | empty => exact fibre_bot ..
  | cons b s _ ih => filter_upwards [ih, fibre_sup (Y b) (s.sup Y)] with p a b; simp [a, b]

theorem fibre_inter (Y : α → (Fam X L).Sub ι) : ∀ᶠ p in general X, (inter Y).fibre p = inter fun a => (Y a).fibre p := fibre_finsetInf ..

private theorem fibre_inter_comap {ι : α → Type} [∀ a, Finite (ι a)] (Y : ∀ a, (Fam X L).Sub (ι a)) (f : ∀ a, Mat κ (ι a)) :
    ∀ᶠ p in general X, (inter fun a => (Y a).comap (f a)).fibre p = inter fun a => ((Y a).fibre p).comap (f a) := by
  filter_upwards [fibre_inter fun a => (Y a).comap (f a), eventually_all.2 fun a => fibre_comap (Y a) (f a)] with p a b; simp only [a, b]

theorem fibre_pi (Y : α → (Fam X L).Sub ι) : ∀ᶠ p in general X, (pi Y).fibre p = .pi fun a => (Y a).fibre p := fibre_inter_comap ..

theorem fibre_sigma {ι : α → Type} [∀ a, Finite (ι a)] (Y : ∀ a, (Fam X L).Sub (ι a)) :
    ∀ᶠ p in general X, (sigma Y).fibre p = sigma fun a => (Y a).fibre p := fibre_inter_comap ..

theorem fibre_reindex (e : ι ≃ κ) : ∀ᶠ p in general X, (Y.reindex e).fibre p = (Y.fibre p).reindex e := fibre_comap ..

variable (κ) in
theorem fibre_left : ∀ᶠ p in general X, (Y.left κ).fibre p = (Y.fibre p).left κ := fibre_inter_comap ..

variable (κ) in
theorem fibre_right : ∀ᶠ p in general X, (Y.right κ).fibre p = (Y.fibre p).right κ := fibre_inter_comap ..

variable (κ) in
theorem fibre_pow (Q : (Fam X L).Sub Unit) : ∀ᶠ p in general X, (Q.pow κ).fibre p = (Q.fibre p).pow κ := fibre_inter_comap ..

theorem fibre_tens (Y' : (Fam X L).Sub κ) : ∀ᶠ p in general X, (Y.tens Y').fibre p = (Y.fibre p).tens (Y'.fibre p) := by
  filter_upwards [fibre_inf (Y.left κ) (Y'.right ι), fibre_left κ Y, fibre_right ι Y'] with p a b c; rw [tens, a, b, c]; rfl

theorem eventually_excess_fibre_eq : ∀ᶠ p in general X, exc (Y.fibre p) (Y'.fibre p) = exc Y Y' := by
  filter_upwards [fibre_sup Y Y', fibre_rk (Y ⊔ Y'), fibre_rk Y'] with p a b c; rw [exc, ← a, b, c]; rfl

theorem fibre_dist : ∀ᶠ p in general X, dist (Y.fibre p) (Y'.fibre p) = dist Y Y' := by
  filter_upwards [eventually_excess_fibre_eq Y Y', eventually_excess_fibre_eq Y' Y] with p a b; simp only [dist_eq_excess_add_excess, a, b]

variable {Y} in
theorem tendsto_fibre {Z : ℕ → (Fam X L).Sub ι} (h : Tendsto Z atTop (𝓝 Y)) :
    ∀ᶠ p in general X, Tendsto (fun n => (Z n).fibre p) atTop (𝓝 (Y.fibre p)) := by
  filter_upwards [eventually_countable_forall.2 fun n => fibre_dist (Z n) Y] with p e
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢; simpa only [e] using h

instance [Complete L] : Complete (Fam X L) where
  complete := Metric.complete_of_cauchySeq_tendsto fun Y h => by
    obtain ⟨b, -, l, z⟩ := cauchySeq_iff_le_tendsto_0.1 h
    let F p := limUnder atTop fun n => (Y n).fibre p
    have near : ∀ᶠ p in general X, ∀ n, dist (F p) ((Y n).fibre p) ≤ b n := by
      filter_upwards [eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun m => fibre_dist (Y n) (Y m)] with p e n
      have c : CauchySeq fun n => (Y n).fibre p := by simpa only [Metric.cauchySeq_iff, e] using h
      exact le_of_tendsto (c.tendsto_limUnder.dist tendsto_const_nhds) ((eventually_ge_atTop n).mono fun m o => e m n ▸ l m n n o le_rfl)
    have f : IsFamily F := .of_near fun ε pos => let ⟨n, o⟩ := (z.eventually (ge_mem_nhds pos)).exists
      ⟨_, isFamily (Y n), near.mono fun _ h => (h n).trans o⟩
    refine ⟨of F, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) z)⟩
    obtain ⟨p, a, e, d⟩ := (near.and ((fibre_of f).and (fibre_dist (Y n) (of F)))).exists
    rw [← d, e, dist_comm]; exact a n

def embOf {K : Lin} [Ranked K] (F : ∀ {ι : Type} [Finite ι], K.Sub ι → X → L.Sub ι) (h : ∀ {ι : Type} [Finite ι] (Y : K.Sub ι), IsFamily (F Y))
    (inf : ∀ {ι : Type} [Finite ι] (Y Y' : K.Sub ι), ∀ᶠ p in general X, F (Y ⊓ Y') p = F Y p ⊓ F Y' p)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (Y : K.Sub ι) (f : Mat ι κ), ∀ᶠ p in general X, F (Y.map f) p = (F Y p).map f)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (Y : K.Sub ι) (f : Mat κ ι), ∀ᶠ p in general X, F (Y.comap f) p = (F Y p).comap f)
    (r : ∀ {ι : Type} [Finite ι] (Y : K.Sub ι), ∀ᶠ p in general X, rk (F Y p) = rk Y) : Emb K (Fam X L) where
  toHom := .mk' (fun Y => of (F Y))
    (fun Y Y' => eq_iff.2 <| by
      filter_upwards [fibre_of (h Y), fibre_of (h Y'), fibre_of (h (Y ⊓ Y')), inf Y Y', fibre_inf (of (F Y)) (of (F Y'))] with p a b c d e; simp only [*])
    (fun f Y => eq_iff.2 <| by filter_upwards [fibre_of (h Y), fibre_of (h (Y.map f)), map Y f, fibre_map (of (F Y)) f] with p a b c d; simp only [*])
    fun f Y => eq_iff.2 <| by filter_upwards [fibre_of (h Y), fibre_of (h (Y.comap f)), comap Y f, fibre_comap (of (F Y)) f] with p a b c d; simp only [*]
  rk_eq Y := let ⟨_, a, b, c⟩ := ((fibre_of (h Y)).and ((r Y).and (fibre_rk (of (F Y))))).exists; c.symm.trans (a ▸ b)

variable (X) in
@[irreducible] def const : Emb L (Fam X L) := embOf (fun N _ => N) .const (by simp) (by simp) (by simp) (by simp)

theorem const_eq (N : L.Sub ι) : const X N = of fun _ => N := by unfold const; rfl

variable (X) in
theorem fibre_const (N : L.Sub ι) : ∀ᶠ p in general X, (const X N).fibre p = N := const_eq (X := X) N ▸ fibre_of (.const N)

instance : (const X : Emb L _).KeepsScalars k := Hom.keepsScalars _ fun a => (const_eq _).trans (isGraph_smul_iff.1 (isGraph a))

@[irreducible] def pull (φ : X' → X) (s : φ.Surjective) (m : Morphism φ := by fun_prop) : Emb (Fam X L) (Fam X' L) :=
  have t {P} := (m.general s).eventually (p := P)
  embOf (fun Y p => Y.fibre (φ p)) (fun Y => (isFamily Y).comp m s) (fun Y Y' => t (fibre_inf Y Y')) (fun Y f => t (fibre_map Y f))
    (fun Y f => t (fibre_comap Y f)) fun Y => t (fibre_rk Y)

theorem fibre_pull {φ : X' → X} (s m) : ∀ᶠ p in general X', (pull φ s m Y).fibre p = Y.fibre (φ p) := by
  unfold pull; exact fibre_of ((isFamily Y).comp m s)

@[simp] theorem pull_const {φ : X' → X} (s m) (N : L.Sub ι) : pull φ s m (const X N) = const X' N := eq_iff.2 <| by
  filter_upwards [fibre_pull (const X N) s m, (m.general s).eventually (fibre_const X N), fibre_const X' N] with p a b c; rw [a, b, c]

theorem pull_pull {φ : X' → X} {ψ : X'' → X'} (s m s' m') : pull ψ s' m' (pull φ s m Y) = pull (fun p => φ (ψ p)) (s.comp s') (m.comp m') Y :=
  eq_iff.2 <| by
    filter_upwards [fibre_pull (pull φ s m Y) s' m', (m'.general s').eventually (fibre_pull Y s m),
      fibre_pull Y (φ := fun p => φ (ψ p)) (s.comp s') (m.comp m')] with p a b c
    rw [a, b, c]

instance {φ : X' → X} (s m) : (pull (L := L) φ s m).KeepsScalars k :=
  Hom.keepsScalars _ fun a => by simpa using pull_const s m (scalar L a)

private theorem exists_graph (f : Matrix κ ι k) : ∃ G : L.Sub (ι ⊕ κ), (∀ x, x ∈ G ↔ act f (fun i => x (.inl i)) = fun a => x (.inr a)) ∧
    ∀ x, x ∈ const X G ↔ act f (fun i => x (.inl i)) = fun a => x (.inr a) := by
  classical exact ⟨scalarKer (f.fromCols (-1)), by simp [add_neg_eq_zero], by simp [add_neg_eq_zero]⟩

omit [Ground k] [Uncountable k] [Ranked L] in
private theorem of_graph {f : Matrix κ ι k} {G : L.Sub (ι ⊕ κ)} (h : ∀ x, x ∈ G ↔ act f (fun i => x (.inl i)) = fun a => x (.inr a)) :
    (∀ N : L.Sub ι, N.scalarMap₂ f = (N.comap .fst ⊓ G).map .snd) ∧ ∀ N : L.Sub κ, N.scalarComap f = (N.comap .snd ⊓ G).map .fst := by
  constructor <;> intro N <;> ext x <;> simp [h, ← (Equiv.sumArrowEquivProdArrow ι κ L.M).symm.exists_congr_right]

private theorem fibre_rel (G : L.Sub α) (f : Mat α ι) (g : Mat α κ) :
    ∀ᶠ p in general X, ((Y.comap f ⊓ const X G).map g).fibre p = ((Y.fibre p).comap f ⊓ G).map g := by
  filter_upwards [fibre_map (Y.comap f ⊓ const X G) g, fibre_inf (Y.comap f) (const X G), fibre_comap Y f, fibre_const X G] with p a b c d
  rw [a, b, c, d]

theorem eventually_fibre_scalarMap_eq (f : Matrix κ ι k) : ∀ᶠ p in general X, (Y.scalarMap₂ f).fibre p = (Y.fibre p).scalarMap₂ f := by
  obtain ⟨G, a, b⟩ := exists_graph (X := X) (L := L) f
  simpa only [(of_graph a).1, (of_graph b).1] using fibre_rel ..

theorem fibre_kcomap (f : Matrix ι κ k) : ∀ᶠ p in general X, (Y.scalarComap f).fibre p = (Y.fibre p).scalarComap f := by
  obtain ⟨G, a, b⟩ := exists_graph (X := X) (L := L) f
  simpa only [(of_graph a).2, (of_graph b).2] using fibre_rel ..

end Fam
open Fam

variable (X) in
def _root_.GaussianFoundations.Class.fam (P : Class L) : Class (Fam X L) where
  Mem Y := ∀ᶠ p in general X, P (Y.fibre p)
  top := (fibre_top X _ L).mono fun _ e => e ▸ P.top
  inf {_ _ Y Y'} h h' := by filter_upwards [h, h', fibre_inf Y Y'] with _ h h' e using e ▸ P.inf h h'
  map {_ _ _ _ f Y} h := by filter_upwards [h, fibre_map Y f] with _ h e using e ▸ P.map h
  comap {_ _ _ _ f Y} h := by filter_upwards [h, fibre_comap Y f] with _ h e using e ▸ P.comap h

variable {P Q : Class L} {Y : (Fam X L).Sub ι}

theorem _root_.GaussianFoundations.Class.fam_apply : P.fam X Y ↔ ∀ᶠ p in general X, P (Y.fibre p) := .rfl
@[gcongr] theorem _root_.GaussianFoundations.Class.fam_mono (l : P ≤ Q) : P.fam X ≤ Q.fam X := fun _ _ _ h => Eventually.mono h fun _ h => l h
theorem _root_.GaussianFoundations.Class.fam_inf : (P ⊓ Q).fam X = P.fam X ⊓ Q.fam X := Class.ext fun _ _ _ => eventually_and

@[simp] theorem _root_.GaussianFoundations.Class.fam_const {N : L.Sub ι} : P.fam X (const X N) ↔ P N :=
  (eventually_congr ((fibre_const X N).mono fun _ e => by rw [e])).trans eventually_const

instance [P.HasScalars k] : (P.fam X).HasScalars k := ⟨fun a => by simpa using Class.fam_const (X := X).2 (P.scalar a)⟩

theorem _root_.GaussianFoundations.Class.Closed.fam (c : P.Closed) : (P.fam X).Closed := fun _ _ => IsSeqClosed.isClosed fun _ _ h t => by
  filter_upwards [eventually_countable_forall.2 h, tendsto_fibre t] with p h t using c.of_tendsto t (.of_forall h)

variable [P.HasScalars k] (φ : PartialRankEmbedding P L') [φ.KeepsScalars k]

variable (X) in
@[irreducible] def _root_.GaussianFoundations.PartialRankEmbedding.fam : PartialRankEmbedding (P.fam X) (Fam X L') :=
  have o {ι : Type} [Finite ι] {Y : (Fam X L).Sub ι} (h : P.fam X Y) := fibre_of ((isFamily Y).pemb h φ)
  { toFun Y := of fun p => φ (Y.fibre p)
    map_inf {_ _ Y Y'} h h' := eq_iff.2 <| by
      filter_upwards [h, h', o h, o h', o (Class.inf _ h h'), fibre_inf Y Y', fibre_inf (of fun p => φ (Y.fibre p)) (of fun p => φ (Y'.fibre p))] with p h h' a b c d e
      rw [e, a, b, c, d, φ.map_inf h h']
    map_map f Y h := eq_iff.2 <| by
      filter_upwards [h, o h, o (Class.map _ (f := f) h), fibre_map Y f, fibre_map (of fun p => φ (Y.fibre p)) f] with p h a b c d
      rw [d, a, b, c, φ.map_map f h]
    map_comap f Y h := eq_iff.2 <| by
      filter_upwards [h, o h, o (Class.comap _ (f := f) h), fibre_comap Y f, fibre_comap (of fun p => φ (Y.fibre p)) f] with p h a b c d
      rw [d, a, b, c, φ.map_comap f h]
    rk_eq {ι _ Y} h := eventually_const (f := general X).1 <| by
      filter_upwards [h, o h, fibre_rk Y, fibre_rk (of fun p => φ (Y.fibre p))] with p h a b c; rw [← c, a, φ.rk_eq h, b] }

theorem Fam.fibre_fam (h : P.fam X Y) : ∀ᶠ p in general X, (φ.fam X Y).fibre p = φ (Y.fibre p) := by
  unfold PartialRankEmbedding.fam; exact fibre_of ((isFamily Y).pemb h φ)

theorem Fam.fam_const {N : L.Sub ι} (h : P N) : φ.fam X (const X N) = const X (φ N) := eq_iff.2 <| by
  filter_upwards [fibre_fam φ (Class.fam_const (X := X).2 h), fibre_const X N, fibre_const X (φ N)] with p a b c; rw [a, b, c]

instance : (φ.fam X).KeepsScalars k := ⟨fun a => ⟨Class.scalar _ a, by simpa using Fam.fam_const (X := X) φ (P.scalar a)⟩⟩

end GaussianFoundations.Points.Construction
