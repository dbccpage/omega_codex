import Gln.GaussianModel.SteinbergForms.Descent.Words.EulerCharacteristic
import Gln.GaussianModel.SteinbergForms.Descent.Words.WordCokernels
import Gln.GaussianModel.SteinbergForms.Descent.Words.WordResolution

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations Finset
variable {Ω : Lin} [Tensor Ω] {I : Type} [Fintype I] [DecidableEq I] {ι κ : Type*}
set_option linter.unusedSectionVars false

variable (I) in
structure LetterRoles where
  (d length : ℕ)
  (coins letters spare : Finset I)
  j : I
  l : List I
  blocks : Blocks (Fin (length + 2)) letters (d + d)
  Rainbow : List I → Prop
  subset : insert j letters ⊆ coins \ spare
  spare_subset : spare ⊆ coins
  many : d + d < #spare
  notMem : j ∉ letters
  nodup : l.Nodup
  off : ∀ k ∈ l, k ∉ coins
  short (x : Fin (length + 2)) : (blocks.list x ++ ([j] ++ l)).length ≤ length
  rainbow (x : Fin (length + 2)) : ∀ c ⊆ coins, #c ≤ d → ∃ f : List I, f.Sublist (blocks.list x ++ l) ∧ (∀ k ∈ f, k ∉ c) ∧ Rainbow f

namespace LetterRoles
variable (π : LetterRoles I)

abbrev all : Set (List I) := words π.letters [π.j] π.l
theorem j_mem : π.j ∈ π.coins := (mem_sdiff.1 (π.subset (mem_insert_self ..))).1
theorem letters_subset : π.letters ⊆ π.coins := (subset_insert ..).trans (π.subset.trans sdiff_subset)
theorem nodup_cons : (π.j :: π.l).Nodup := List.nodup_cons.2 ⟨(π.off _ · π.j_mem), π.nodup⟩
theorem off_letters : ∀ k ∈ π.j :: π.l, k ∉ π.letters := List.forall_mem_cons.2 ⟨π.notMem, fun k m n => π.off k m (π.letters_subset n)⟩

end LetterRoles

structure SecondFactorBundle (π : LetterRoles I) (B η : ℝ) (C : Class Ω) where
  (priv mark A : Set Site)
  N : Mod Ω I
  unit : ℝ
  q : I → Ω.Map Unit Unit
  ρ : Ω.Sub Unit
  Φ : Ω.Sub (Word I ⊕ Unit)
  subset : A ⊆ priv
  unit_pos : 0 < unit
  on_top (t : Finset I) : On (priv \ A) (N t).top
  on_rel (t : Finset I) : On ((priv ∪ mark) \ A) (N t).rel
  on_q (a : I) : On priv (q a).graph
  on_ρ : On (priv ∪ mark) ρ
  on_Φ : On (priv \ A) Φ
  packing : IsPacking Φ
  apart : (∀ t, (N t).In (Apart Φ)) ∧ ∀ a, (Apart Φ).HasMap (q a)
  mem : C Φ ∧ (∀ t, (N t).In C) ∧ ∀ a, C.HasMap (q a)
  acts : Acts q N
  dep (t : Finset I) : N t = N (t ∩ π.coins)
  zero : ∀ a ∉ π.coins, q a = 0
  bound (t : Finset I) : (N t).dim ≤ B * unit
  vanish {t c : Finset I} : t ∪ c ⊆ π.coins → Disjoint t c → π.d < #c → (N.cut c t).dim ≤ η * unit

variable {π : LetterRoles I} {B : ℝ}

namespace SecondFactorBundle
variable {η : ℝ} {C : Class Ω} (K : SecondFactorBundle π B η C) (u : ℝ) (V : Mod Ω I)

structure Fits : Prop where
  pos : 0 < u
  lies (t : Finset I) : (V t).In (On K.A)
  acts : Acts K.q V
  bound (t : Finset I) : (V t).dim ≤ B * u

def Solves : Prop := ∀ a ∈ π.coins, ∀ b ∈ π.coins, ∀ t, a ≠ b → a ∉ t → b ∉ t →
  exc ((K.q b * (1 + K.q a)).image ((V * K.N : Mod Ω I) (insert a (insert b t))).top) ((V * K.N : Mod Ω I) t).rel ≤ η * (u * K.unit)

structure Tame : Prop extends K.Fits u V where
  dep (t : Finset I) : V t = V (t ∩ π.coins)
  step {t c : Finset I} {k : I} : insert k (t ∪ c) ⊆ π.coins → Disjoint t c → k ∉ t → k ∉ c →
    (V.cut (insert k c) t).dim + (V.cut c (insert k t)).dim - (V.cut c t).dim ≤ η * u
  vanish {t c : Finset I} : t ∪ c ⊆ π.coins → Disjoint t c → π.d < #c → (V.cut c t).dim ≤ η * u
  into {k : I} {t : Finset I} : k ∈ π.coins → k ∉ t →
    exc ((1 + K.q k).image ((V * K.N : Mod Ω I) (insert k t)).top) ((V * K.N).mod K.ρ t).rel ≤ η * (u * K.unit)
  fixes {k : I} {t : Finset I} : k ∈ π.coins → k ∉ t →
    exc ((K.q k).image (((V * K.N : Mod Ω I) (insert k t)).top ⊓ K.ρ)) ((V * K.N : Mod Ω I) t).rel ≤ η * (u * K.unit)

def module (R : Obj Ω) : Mod Ω I := V * (K.N * .const R)

def _root_.SteinbergForms.ModuleWords.LetterRoles.above (π : LetterRoles I) (b : ℕ) : Set (List I) := if b < π.length then ∅ else deg π.all (b + 1)

def piece (b : ℕ) : Obj Ω := letI p := packed K.Φ K.q (π.above b) (deg π.all b) (V * K.N) .univ; .of p.1 p.2

variable {K u V} (f : K.Fits u V)
include f

theorem Fits.on_top (t) : On K.priv ((V * K.N : Mod Ω I) t).top := Class.inf _ (On.mono (f.lies t).top K.subset) (On.mono (K.on_top t) Set.sdiff_subset)

theorem Fits.on (t) : ((V * K.N : Mod Ω I) t).In (On (K.priv ∪ K.mark)) := ((f.lies t).on (K.subset.trans Set.subset_union_left)).mul
  ⟨On.inl (On.mono (K.on_top t) Set.sdiff_subset), On.mono (K.on_rel t) Set.sdiff_subset⟩

theorem Fits.apart (t) : ((V * K.N : Mod Ω I) t).In (Apart K.Φ) :=
  .mul ⟨On.indep (f.lies t).top K.on_Φ Set.disjoint_sdiff_right, On.indep (f.lies t).rel K.on_Φ Set.disjoint_sdiff_right⟩ (K.apart.1 t)

theorem Fits.piece (b) : (K.piece V b).pair = packed K.Φ K.q (π.above b) (deg π.all b) (V * K.N) .univ :=
  Prod.ext rfl (inf_eq_right.2 (pack_mono ((f.acts.mul K.acts).ties_le_src (by simp))))

end SecondFactorBundle

variable {η u v : ι → ℝ} {C : ι → Class Ω} (K : ∀ i, SecondFactorBundle π B (η i) (C i)) {V : ι → Mod Ω I} {R : ι → Obj Ω}

theorem Small.of_le_mul {f : ι → ℝ} (h : ∀ i, f i ≤ B * u i) : Small u f := ⟨|B|, abs_nonneg _, fun i => (h i).trans (abs_mul B _ ▸ le_abs_self _)⟩

abbrev stem : Stem Ω I η := ⟨(K · |>.priv), (K · |>.mark), (K · |>.N), (K · |>.unit), π.coins, π.d, (K · |>.unit_pos),
  fun i t => On.mono ((K i).on_top t) Set.sdiff_subset, fun i t => On.mono ((K i).on_rel t) Set.sdiff_subset, fun t => .of_le_mul (K · |>.bound t),
  fun a b c => .of_le (K · |>.vanish a b c)⟩

variable {K}

theorem Stem.IsRegular.comp (r : (stem K).IsRegular v R) (p : κ → ι) : (stem fun i => K (p i)).IsRegular (fun i => v (p i)) fun i => R (p i) :=
  have ⟨Z, z, b⟩ := r.bound; ⟨⟨fun _ => r.top _, fun _ => r.rel _, Z ∘ p, fun _ => z _, b.comp p⟩, fun a b c d => (r.step a b c d).comp p⟩

theorem Regular.dep {s T : Finset I} {d} (h : Regular u V ∅ T d) (e : ∀ i t, V i t = V i (t ∩ T)) : Regular u V s (s ∪ T) d := by
  have k (i c t) : (V i).cut c t = (V i).cut c (t ∩ T) := Obj.ext congr($(e i t).top) (congrArg₂ (· ⊔ ·) congr($(e i t).rel)
    (sup_congr rfl fun k _ => by rw [e i, e i (insert k (t ∩ T))]; congr 2; ext; simp; tauto))
  constructor
  · intro t c j a b n x y
    refine (h.step (t := t ∩ T) (by simp) (by
          clear * - a b n x; simp only [Finset.subset_iff, Finset.disjoint_left, Finset.ext_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_inter, Finset.mem_compl, List.mem_toFinset, List.mem_cons] at *; grind only) (n.mono_left inter_subset_left) (mt mem_of_mem_inter_left x) y).mono fun i => ?_
    rw [k i _ t, k i c t, k i c (insert j t), insert_inter_of_mem (by
          clear * - a b x; simp only [Finset.subset_iff, Finset.disjoint_left, Finset.ext_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_inter, Finset.mem_compl, List.mem_toFinset, List.mem_cons] at *; grind only)]
  · intro t c a b n x
    exact (h.vanish (t := t ∩ T) (by simp) (by
          clear * - a b n; simp only [Finset.subset_iff, Finset.disjoint_left, Finset.ext_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_inter, Finset.mem_compl, List.mem_toFinset, List.mem_cons] at *; grind only) (n.mono_left inter_subset_left) x).mono fun i => by rw [← k]

section
variable (f : ∀ i, (K i).Fits (u i) (V i)) (r : (stem K).IsRoot v R)
include r

theorem Stem.IsRoot.off (i) : (R i).In (On (K i).privᶜ) := ⟨On.mono (r.top i) (Set.compl_subset_compl.2 Set.subset_union_left), r.rel i⟩

theorem Stem.IsRoot.twigs (i t) : ((K i).N t * R i).In (On (K i).Aᶜ) :=
  .mul ⟨On.mono ((K i).on_top t) fun _ => And.right, On.mono ((K i).on_rel t) fun _ => And.right⟩ ((r.off i).on (Set.compl_subset_compl.2 (K i).subset))

theorem Stem.IsRoot.small_colouredForest (t) : Small (fun i => (K i).unit * v i) fun i => ((K i).N t * R i).dim := r.small ((stem K).holds · t) ((stem K).bound t)

include f

theorem dim_module (i t) : ((K i).module (V i) (R i) t).dim = (V i t).dim * ((K i).N t * R i).dim := Obj.dim_mul ((f i).lies t) (r.twigs i t)

theorem small_module (t) : Small (fun i => u i * ((K i).unit * v i)) fun i => ((K i).module (V i) (R i) t).dim := by
  simp only [dim_module f r]; exact (Small.of_le_mul (f · |>.bound t)).mul (r.small_colouredForest t) (by simp)

theorem module_eq (i) : (K i).module (V i) (R i) = V i * (K i).N * .const (R i) := Mod.ext <| funext fun t => .symm <| Obj.mul_assoc
  (Pair.In.apart ⟨On.mono ((K i).on_top t) fun _ => And.right, On.mono ((K i).on_rel t) fun _ => And.right⟩ ((f i).lies t).pair).symm
  ((r.off i).pair.apart (((f i).lies t).on (K i).subset).pair).symm
  (have h := (stem K).holds i t; ⟨On.indep_compl h.on.top (r.top i), On.indep_compl h.rel (r.top i), On.indep_compl h.top (r.rel i)⟩)

theorem acts_module (i) : Acts (K i).q ((K i).module (V i) (R i)) := (f i).acts.mul ((K i).acts.mul (V := .const (R i))
  ⟨⟨Mod.top_anti _, fun _ => image_le (On.indep_compl ((K i).on_q _) (r.off i).top)⟩, Mod.rel_anti _, fun _ => image_le (On.indep_compl ((K i).on_q _) (r.rel i))⟩)

theorem under_module {g : ι → Ω.Map Unit Unit} {X Y : ι → Ω.Sub Unit} {t} (h : ∀ i, exc ((g i).image (X i)) (Y i) ≤ η i * (u i * (K i).unit))
    (o : ∀ i, (On (K i).priv).HasMap (g i)) (x : ∀ i, On ((K i).priv ∪ (K i).mark) (X i)) (y : ∀ i, On ((K i).priv ∪ (K i).mark) (Y i))
    (l : ∀ i, (g i).image (X i) ≤ ((V i * (K i).N : Mod Ω I) t).top) : Under (fun i => η i * (u i * ((K i).unit * v i)))
      (fun i => (g i).image (X i ⊓ (R i).top)) fun i => Y i ⊓ (R i).top ⊔ ((V i * (K i).N : Mod Ω I) t).top ⊓ (R i).rel :=
  Small.cast (((r.under (Small.of_le h) (fun i => Class.HasMap.image (On.inl (o i)) (x i)) y).left fun i =>
    image_inf_le le_rfl (image_le (On.indep_compl (o i) (r.off i).top))).right fun i => sup_le_sup_left (inf_le_inf_right _ (l i)) _)

omit f r in
theorem Acts.one_add {q} {U : Mod Ω I} (h : Acts q U) {a t} (n : a ∉ t) : (1 + q a).image (U (insert a t)).top ≤ (U t).top :=
  (Lin.Map.image_add_le ..).trans (sup_le (by simpa using U.top_le) (h.top.image n))

theorem obeys_module (s : ∀ i, (K i).Solves (u i) (V i)) (a) (x : a ∈ π.letters) (b) (y : b ∈ π.letters) (t) (n : a ≠ b) (p : a ∉ t) (q : b ∉ t) :
    Obeys (fun i => η i * (u i * ((K i).unit * v i))) (fun i => (K i).module (V i) (R i)) (K · |>.q) a b t := by
  simp only [Obeys, module_eq f r]
  exact under_module f r (s · a (π.letters_subset x) b (π.letters_subset y) t n p q) (fun i => .comp ((K i).on_q b) (.add .one ((K i).on_q a)))
    (f · |>.on _ |>.top) (f · |>.on _ |>.rel) fun i => have h := (f i).acts.mul (K i).acts
      (Lin.Map.image_comp ..).trans_le ((Lin.Map.image_mono _ (h.one_add (by simp [n, p]))).trans (h.top.image q))

theorem dim_piece (i b) : ((K i).piece (V i) b * R i).dim =
    (size ((K i).module (V i) (R i)) (deg π.all b) - rank (K i).q ((K i).module (V i) (R i)) (π.above b) (deg π.all b)) / Nat.card (Word I) := by
  have p := On.mono (K i).on_Φ Set.sdiff_subset
  have a : (R i).In (Apart (K i).Φ) := ⟨(On.indep_compl p (r.off i).top).symm, (On.indep_compl p (r.rel i)).symm⟩
  have h := acts_module f r i; rw [module_eq f r] at h ⊢
  rw [← dim_packed (K i).packing (fun t => ((f i).apart t).mul a) (K i).apart.2 h, packed_mul (K i).packing (f i).apart (K i).apart.2 (fun _ _ => rfl) a
    fun w _ => ⟨⟨On.indep_compl ((f i).on _).top (r.top i), On.indep_compl ((f i).on _).rel (r.top i)⟩, fun a _ => On.indep_compl ((K i).on_q a) (r.off i).top⟩,
    ← (f i).piece]; rfl

theorem mod_module (i t) : ((K i).module (V i) (R i)).mod (K i).ρ t = (V i * (K i).N).mod (K i).ρ t * R i := by
  rw [module_eq f r]; refine Obj.ext rfl ?_
  rw [Obj.mul_rel, Mod.mod_rel, Mod.mod_rel, (On.indep_compl ((f i).on t).rel (r.top i)).sup_inf
    (On.indep_compl (Class.inf _ ((f i).on t).top (K i).on_ρ) (r.top i)), inf_right_comm _ (K i).ρ, sup_right_comm]; rfl

end

section
variable (h : ∀ i, (K i).Tame (u i) (V i)) (r : (stem K).IsRegular v R)
include h r

theorem splits_module : Splits π.coins (fun i => η i * (u i * ((K i).unit * v i))) (fun i => (K i).module (V i) (R i)) (K · |>.q) (K · |>.ρ) := by
  have f (i) := (h i).toFits
  refine ⟨acts_module f r.1, fun {k t} m n => ?_, fun {k t} m n => ?_⟩
  · simp only [mod_module f r.1]; simp only [module_eq f r.1]
    exact under_module f r.1 (h · |>.into m n) (fun i => .add .one ((K i).on_q k)) (f · |>.on _ |>.top)
      (fun i => Class.sup _ ((f i).on _).rel (Class.inf _ ((f i).on _).top (K i).on_ρ)) fun i => ((f i).acts.mul (K i).acts).one_add n
  simp only [module_eq f r.1]
  exact (under_module f r.1 (h · |>.fixes m n) (K · |>.on_q k) (fun i => Class.inf _ ((f i).on _).top (K i).on_ρ) (f · |>.on _ |>.rel)
    fun i => (Lin.Map.image_mono _ inf_le_left).trans (((f i).acts.mul (K i).acts).top.image n)).left fun _ => Lin.Map.image_mono _ (inf_right_comm ..).le

theorem regular_module (s) : Regular (fun i => η i * (u i * ((K i).unit * v i))) (fun i => (K i).module (V i) (R i)) s (s ∪ π.coins) (π.d + π.d) :=
  (Regular.mul ⟨fun _ a b c d => .of_le (h · |>.step a b c d), fun _ a b c => .of_le (h · |>.vanish a b c)⟩ r.regular (h · |>.lies) r.twigs
    (fun t => .of_le_mul (h · |>.bound t)) r.small_colouredForest).dep fun i t => congr($((h i).dep t) * ($((K i).dep t) * R i))

theorem homol_tame {t : List I} (s : t.Sublist π.l) {a} (l : a ≤ π.length + 1) :
    Near (fun i => η i * (u i * ((K i).unit * v i))) (fun i => homol (K i).q ((K i).module (V i) (R i)) (words π.letters (π.j :: t) []) a)
      fun i => if a = t.length + 1 then ((V i * (K i).N).mod (K i).ρ {π.j} * R i).dim else 0 := by
  have g := regular_module h r t.toFinset
  have o (k) (m : k ∈ t) := π.off k (s.subset m)
  have x := π.subset; have y := π.spare_subset
  have e := (splits_module h r).regular (j := π.j) g (by simp [π.j_mem]) (subset_inter y (y.trans subset_union_right)) π.many
    (by simpa using (o _ · π.j_mem)) (mem_sdiff.1 (x (mem_insert_self ..))).2
  refine (Splits.homol_le (a := a) π.blocks (π.nodup_cons.sublist (s.cons_cons _)) (fun k m => π.off_letters k ((s.cons_cons _).subset m)) (by simp; omega)
    (small_module (h · |>.toFits) r.1) (splits_module h r) π.letters_subset (g.mono (by simp) (by
          clear * - x; simp only [Finset.subset_iff, Finset.disjoint_left, Finset.ext_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_inter, Finset.mem_compl, List.mem_toFinset, List.mem_cons] at *; grind only))
    (e.mono (by simp) (by
          clear * - o x y; simp only [Finset.subset_iff, Finset.disjoint_left, Finset.ext_iff, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_inter, Finset.mem_compl, List.mem_toFinset, List.mem_cons] at *; grind only)) nofun).congr fun i => ?_
  have k : (π.j :: t).toFinset ∩ π.coins = {π.j} := by ext k; have := o k; simp; have := π.j_mem; aesop
  rw [mod_module (h · |>.toFits) r.1]; simp only [Mod.mod, Mod.mul_apply, (h i).dep (π.j :: t).toFinset, (K i).dep (π.j :: t).toFinset, k]; rfl

end

theorem homol_flat (f : ∀ i, (K i).Fits (u i) (V i)) (s : ∀ i, (K i).Solves (u i) (V i)) (d : ∀ f, π.Rainbow f → Defect (fun i => η i * u i) V f)
    (r : (stem K).IsRegular v R) : Small (fun i => η i * (u i * ((K i).unit * v i))) fun i => homol (K i).q ((K i).module (V i) (R i)) π.all (π.length + 1) :=
  small_words (acts_module f r.1) (fun x => (π.blocks.nodup x).append π.nodup_cons fun k a b => π.off_letters k b (π.blocks.mem x k a).2) π.blocks.mem
    π.off_letters (fun i k m => (K i).zero k (π.off k m)) (obeys_module f r.1 s) (by simp) (.inr fun x => Nat.lt_succ_of_le (π.short x)) fun x w _ n =>
      r.regular.small_mul (f · |>.lies) r.twigs (fun t => .of_le_mul (f · |>.bound t)) r.small_colouredForest n (.trans (by simp) (List.sublist_append_right ..))
        (fun i w _ => congr($((K i).dep _) * R i)) (by simp) (fun c a b => (π.rainbow x c a b).imp fun f h => ⟨h.1, h.2.1, d f h.2.2⟩) _

theorem neg_homol (f : ∀ i, (K i).Fits (u i) (V i)) (s : ∀ i, (K i).Solves (u i) (V i)) (r : (stem K).IsRoot v R) (a) :
    Small (fun i => η i * (u i * ((K i).unit * v i))) fun i => -homol (K i).q ((K i).module (V i) (R i)) π.all a :=
  convex_words.small (acts_module f r) (obeys_words π.off_letters (fun i k m => (K i).zero k (π.off k m)) (obeys_module f r s)) a

end SteinbergForms.ModuleWords
