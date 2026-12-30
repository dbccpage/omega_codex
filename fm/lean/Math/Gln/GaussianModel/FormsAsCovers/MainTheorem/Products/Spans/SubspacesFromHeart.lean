import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.LatticesWithLength
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.ImageModuloNull
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.SaturatedSubobjects
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Ambient.CompleteLength

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing GaussianFoundations.Laurent QuaternionForms Filter Topology Real Products.Union FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Regular
open GenericFibreTheory.Rational (toQuot)
open FormsAsCovers.Rate.Roof (serreQuotientRank)
open Sized (size)

structure Sight (r : ℕ) (k : Type) [OpField k] (K ε ν : ℝ) where
  s : Setting r
  τ : Stability s.D
  ideal : ∃ z, Good τ z K ∧ ∀ v, |(z v).re| = |(Ordinary.ideal r v).re|
  H : s.D ⥤ Serre.Quot (BigLength.null kᵐᵒᵖ)
  [additive : H.Additive]
  near {X Y : s.D} (f : X ⟶ Y) : |(serreQuotientRank (H.map f)).toReal / ν - (τ.rankFn 0).r f| ≤ ε * (τ.mass X + τ.mass Y)

structure HeartRankSequence (ι : Type) where
  𝒰 : Ultrafilter ι
  {r : ℕ}
  {K β : ℝ}
  (c u : ℚ≥0)
  k : ι → Type
  [field (n : ι) : OpField (k n)]
  (ε ν unit : ι → ℝ)
  null : Tendsto ε 𝒰 (𝓝 0)
  pos (n : ι) : 0 < ν n ∧ 0 < unit n
  S (n : ι) : Sight r (k n) K (ε n) (ν n)
  drops (n : ι) : Drops (S n).τ K (c * u) β
  Scalar : ℚ≥0 → Type

attribute [instance] Sight.additive HeartRankSequence.field

variable {ι : Type} (T : HeartRankSequence ι)

namespace HeartRankSequence
abbrev Obj := ∀ n, (T.S n).s.D
def Bounded (X : T.Obj) : Prop := ∃ C, ∀ᶠ n in T.𝒰, (T.S n).τ.mass (X n) ≤ C * T.unit n
abbrev rank {X Y : T.Obj} (f : ∀ n, X n ⟶ Y n) (n : ι) : ℝ := ((T.S n).τ.rankFn 0).r (f n) / T.unit n

variable {T} in
theorem Bounded.of_le {X Y Z} (h : T.Bounded X) (k : T.Bounded Y) (c : ℕ) (l : ∀ n, (T.S n).τ.mass (Z n) ≤ c * ((T.S n).τ.mass (X n) + (T.S n).τ.mass (Y n))) : T.Bounded Z :=
  let ⟨a, h⟩ := h; let ⟨b, k⟩ := k; ⟨c * (a + b), by filter_upwards [h, k] with n h k; grw [l, h, k]; linarith⟩

structure Space where
  V (n : ι) : ModuleCat.{0} (T.k n)ᵐᵒᵖ
  [finite (n : ι) : Module.Finite (T.k n)ᵐᵒᵖ (V n)]
  X : T.Obj
  iso (n : ι) : (toQuot _).obj (V n) ≅ (T.S n).H.obj (X n)
  bounded : T.Bounded X

attribute [instance] Space.finite
end HeartRankSequence

namespace HeartRankSequence.Space
variable {T} (P : T.Space) {Q : T.Space}

def Sub := ∀ n, Submodule (T.k n)ᵐᵒᵖ (P.V n)
instance : CompleteLattice P.Sub := inferInstanceAs (CompleteLattice (∀ n, Submodule (T.k n)ᵐᵒᵖ (P.V n)))
abbrev Part := Order.Ideal P.Sub

structure Witness where
  {Y : T.Obj}
  y (n : ι) : Y n ⟶ P.X n
  bounded : T.Bounded Y

variable {P} {A B : P.Sub} {w v : P.Witness} {I J : P.Part}

def Shows (A : P.Sub) (w : P.Witness) : Prop := ∀ n, IsImage (P.iso n) (A n) ((T.S n).H.map (w.y n))
def Witness.Low (w : P.Witness) : Prop := ∀ᶠ δ in 𝓝 0, ∀ n, (T.S n).τ.below (π / 2 - δ) (w.Y n)
abbrev Witness.sup (w v : P.Witness) : P.Witness := ⟨fun n => biprod.desc (w.y n) (v.y n), w.bounded.of_le v.bounded 1 (by simp)⟩
abbrev Witness.comp (w : P.Witness) (f : ∀ n, P.X n ⟶ Q.X n) : Q.Witness := ⟨fun n => w.y n ≫ f n, w.bounded⟩
theorem Witness.Low.sup (h : w.Low) (k : v.Low) : (w.sup v).Low := (h.and k).mono fun _ h n => (IsExt.biprod _ _).below₂ (h.1 n) (h.2 n)

variable (P Q) in
def Lifts (n : ι) (φ : P.V n ⟶ Q.V n) (f : P.X n ⟶ Q.X n) : Prop := (toQuot _).map φ ≫ (Q.iso n).hom = (P.iso n).hom ≫ (T.S n).H.map f

variable (φ : ∀ n, P.V n ⟶ Q.V n)
def IsMap : Prop := ∀ n, ∃ f, Lifts P Q n (φ n) f
def push (A : P.Sub) : Q.Sub := fun n => (A n).map (φ n).hom
def pull (A : Q.Sub) : P.Sub := fun n => (A n).comap (φ n).hom
theorem gc : GaloisConnection (push φ) (pull φ) := fun _ _ => forall_congr' fun _ => Submodule.map_le_iff_le_comap
abbrev map : P.Part → Q.Part := Union.image (gc φ).monotone_l
abbrev comap : Q.Part → P.Part := Union.image (gc φ).monotone_u
variable {φ}

theorem Witness.exists (w : P.Witness) : ∃ A, Shows A w := Classical.skolem.1 fun n => exists_isImage (P.iso n) _
theorem Shows.top : Shows ⊤ ⟨fun _ => 𝟙 _, P.bounded⟩ := fun n => (T.S n).H.map_id _ ▸ IsImage.top
theorem Shows.sup (h : Shows A w) (k : Shows B v) : Shows (A ⊔ B) (w.sup v) := fun n => (h n).sup (k n) fun _ q =>
  ⟨fun o => ⟨by simpa [← Functor.map_comp_assoc] using (T.S n).H.map biprod.inl ≫= o, by simpa [← Functor.map_comp_assoc] using (T.S n).H.map biprod.inr ≫= o⟩,
    fun o => by simp [biprod.desc_eq, o]⟩
theorem Shows.push (h : Shows A w) {f} (k : ∀ n, Lifts P Q n (φ n) (f n)) : Shows (push φ A) (w.comp f) := fun n => (T.S n).H.map_comp .. ▸ (h n).map (k n)

def term (A B : P.Sub) (n : ι) : ℝ := xs (A n) (B n) / T.ν n / T.unit n

theorem term_le {A' B' : Q.Sub} {n} (h : xs (A n) (B n) ≤ xs (A' n) (B' n)) : term A B n ≤ term A' B' n := by
  obtain ⟨_, _⟩ := T.pos n; unfold term; gcongr

theorem Shows.near (h : Shows A w) : Tendsto (fun n => term A ⊥ n - T.rank w.y n) T.𝒰 (𝓝 0) := by
  obtain ⟨⟨a, p⟩, b, q⟩ := And.intro w.bounded P.bounded
  refine squeeze_zero_norm' ?_ (by simpa using T.null.abs.mul_const (a + b))
  filter_upwards [p, q] with n p q
  have := (T.S n).near (w.y n); have := (T.S n).τ.mass_nonneg (w.Y n); have := (T.S n).τ.mass_nonneg (P.X n)
  rw [term, ← sub_div, norm_div, norm_of_nonneg (T.pos n).2.le, div_le_iff₀ (T.pos n).2, mul_assoc, add_mul]
  grw [← p, ← q, ← le_abs_self]
  exact (congrArg (|ENNReal.toReal · / _ - _|) ((h n).rank.trans (Rk.top_bot_subtype (A n)))).ge.trans ‹_›

theorem tendsto_size (A : P.Sub) : Tendsto (term A ⊥) T.𝒰 (𝓝 (limUnder T.𝒰 (term A ⊥))) := by
  obtain ⟨C, h⟩ := P.bounded
  refine tendsto_nhds_limUnder (((isCompact_Icc (a := 0) (b := C + 1)).ultrafilter_le_nhds' (T.𝒰.map (term A ⊥)) ?_).imp fun _ => And.right)
  refine (h.and ((Shows.top (P := P)).near.eventually_le_const one_pos)).mono fun n ⟨a, b⟩ =>
    ⟨div_nonneg (div_nonneg (relLength_nonneg ..) (T.pos n).1.le) (T.pos n).2.le, (term_le (A' := (⊤ : P.Sub)) (B' := ⊥) (relLength_mono₂ le_top le_rfl)).trans ?_⟩
  simp only [rank, RankFn.r_id, dim_rankFn] at b
  linarith [(div_le_iff₀ (T.pos n).2).2 (((T.S n).τ.rk_le_mass 0 _).trans a)]

instance : Sized P.Sub where
  size A := limUnder T.𝒰 (term A ⊥)
  mono A B l := le_of_tendsto_of_tendsto' (tendsto_size A) (tendsto_size B) fun n => term_le (relLength_mono₂ (l n) le_rfl)
  mod A B := tendsto_nhds_unique ((tendsto_size _).add (tendsto_size _)) <| ((tendsto_size A).add (tendsto_size B)).congr fun n => by
    simp only [term, ← add_div]; congr 2
    exact show xs (A n) ⊥ + xs (B n) ⊥ = xs (A n ⊔ B n) ⊥ + xs (A n ⊓ B n) ⊥ by linarith [excess_eq_sup_bot_sub_bot (A n) (B n), relLength_eq_sub_inf (A n) (B n)]

theorem tendsto_ex (A B : P.Sub) : Tendsto (term A B) T.𝒰 (𝓝 (ex A B)) :=
  ((tendsto_size _).sub (tendsto_size _)).congr fun n => by simp only [term, ← sub_div]; rw [excess_eq_sup_bot_sub_bot (A n) (B n)]; rfl

theorem ex_le {A' B' : Q.Sub} (h : ∀ n, xs (A n) (B n) ≤ xs (A' n) (B' n)) : ex A B ≤ ex A' B' :=
  le_of_tendsto_of_tendsto' (tendsto_ex ..) (tendsto_ex ..) fun n => term_le (h n)

variable (φ)
theorem ex_push (A : P.Sub) (B : Q.Sub) : ex (push φ A) B = ex A (pull φ B) :=
  tendsto_nhds_unique (tendsto_ex (push φ A) B) ((tendsto_ex A (pull φ B)).congr fun n => congr($((relLength_map_left (φ n).hom (A n) (B n)).symm) / _ / _))
theorem ex_map (I : P.Part) (J : Q.Part) : ex (map φ I) J = ex I (comap φ J) := by
  have a := large_ex ((tendsto_image (gc φ).monotone_l I).comp tendsto_fst) (tendsto_snd (g := large J))
  have b := large_ex (tendsto_fst (f := large I)) ((tendsto_image (gc φ).monotone_u J).comp tendsto_snd)
  simp only [Function.comp_apply, ex_push] at a b; exact tendsto_nhds_unique a b
theorem shrinks_push : Shrinks (push φ) := fun A B => ex_le (A := push φ A) (B := push φ B) (A' := A) (B' := B) fun n => relLength_map_le₂ (φ n).hom (A n) (B n)
theorem shrinks_map : Shrinks (map φ) := (shrinks_push φ).image _
theorem shrinks_comap : Shrinks (comap φ) := Shrinks.image (fun A B => ex_le (A := pull φ A) (B := pull φ B) (A' := A) (B' := B) fun n => relLength_comap_le₂ (φ n).hom (A n) (B n)) _
variable {φ}

namespace Shows
variable (h : Shows A w)
include h

theorem size : Tendsto (T.rank w.y) T.𝒰 (𝓝 (Sized.size A)) := by simpa using! (tendsto_size A).sub h.near

theorem ex (k : Shows B v) {Z : T.Obj} {p : ∀ n, _ ⟶ Z n} (t : ∀ n, IsTri (v.y n) (p n)) : Tendsto (T.rank fun n => w.y n ≫ p n) T.𝒰 (𝓝 (Spans.ex A B)) :=
  ((h.sup k).size.sub k.size).congr fun n => by
    rw [← sub_div, ← rank_quot _ (t n) (biprod.inr_desc ..)]
    exact congrArg (· / _) ((RankFn.le_of_right _ biprod.fst (by ext <;> simp [(t n).zero])).antisymm (RankFn.le_of_right _ biprod.inl))

theorem within (k : Shows B v) (l : ∀ n, ∃ f, f ≫ v.y n = w.y n) : A ≲ B := by
  choose Z p t using fun n => IsTri.cone (v.y n)
  exact le_of_tendsto' (h.ex k t) fun n => let ⟨f, e⟩ := l n; by simp [rank, ← e, (t n).zero, RankFn.zero]

end Shows

def Seen (A : P.Sub) : Prop := ∃ w, Shows A w
def Low (A : P.Sub) : Prop := ∃ w, Shows A w ∧ w.Low
theorem Seen.sup : Seen A → Seen B → Seen (A ⊔ B) | ⟨_, h⟩, ⟨_, k⟩ => ⟨_, h.sup k⟩
theorem Low.sup : Low A → Low B → Low (A ⊔ B) | ⟨_, h, a⟩, ⟨_, k, b⟩ => ⟨_, h.sup k, a.sup b⟩
theorem Low.push (k : IsMap φ) : Low A → Low (push φ A) | ⟨_, h, a⟩ => ⟨_, h.push fun n => (k n).choose_spec, a⟩
open ZeroObject in
theorem Low.bot : Low (⊥ : P.Sub) := ⟨⟨fun n => (0 : 0 ⟶ P.X n), 0, .of_forall fun n => by simp [(T.S n).τ.mass_zero (isZero_zero _)]⟩,
  fun n => by rw [Functor.map_zero]; exact IsImage.bot, .of_forall fun _ _ => .zero (isZero_zero _)⟩

theorem Seen.meet {B : Q.Sub} (m : IsMap φ) : Seen A → Seen B → ∃ C, A ⊓ pull φ B ≋ C ∧ Seen C := by
  rintro ⟨w, h⟩ ⟨v, k⟩
  choose f m using m
  choose Z p t using fun n => IsTri.cone (v.y n)
  choose Y i t' using fun n => IsTri.cocone ((w.y n ≫ f n) ≫ p n)
  obtain ⟨C, c⟩ := Witness.exists ⟨fun n => i n ≫ w.y n, w.bounded.of_le (v.bounded.of_le (Z := Z) Q.bounded 1 fun n => by
    push_cast; linarith [(T.S n).τ.isNorm.le₃ (t n).isExt]) 1 fun n => by push_cast; linarith [(T.S n).τ.isNorm.le₁ (t' n).isExt]⟩
  have le : C ≲ A ⊓ pull φ B := (c.within h fun n => ⟨_, rfl⟩).le_inf ((ex_push ..).ge.trans ((c.push m).within k fun n => (t n).lift _ (by simpa using (t' n).zero)))
  refine ⟨C, ⟨?_, le⟩, _, c⟩
  have := le_of_tendsto_of_tendsto' h.size (c.size.add ((h.push m).ex k t)) fun n => by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [((T.S n).τ.rankFn 0).sylvester (i n) (w.y n), ((T.S n).τ.rankFn 0).exact (t' n)]) (T.pos n).2.le
  rw [ex_push, ex_eq] at this; rw [Within, le.ex_eq]; linarith

def Wide (I : P.Part) : Prop := ∃ J, I ≋ J ∧ ∃ᶠ A in large J, Seen A

theorem Seen.wide (h : Seen A) : Wide (.principal A) := ⟨_, .rfl, by simpa [large_principal]⟩

namespace Wide

theorem alike (k : I ≋ J) : Wide J → Wide I := .imp fun _ => .imp_left k.trans

theorem top : Wide (⊤ : P.Part) := Order.Ideal.principal_top (P := P.Sub) ▸ Seen.wide ⟨_, .top⟩

theorem iSup {κ : Sort*} [Nonempty κ] {I : κ → P.Part} (h : ∀ k, Wide (I k)) : Wide (⨆ k, I k) := by
  choose J e f using h
  exact ⟨⨆ k, J k, ⟨.iSup_le fun k => (e k).1.mono le_rfl (le_iSup ..), .iSup_le fun k => (e k).2.mono le_rfl (le_iSup ..)⟩, frequently_iSup Seen.sup f⟩

theorem sup (h : Wide I) (k : Wide J) : Wide (I ⊔ J) := sup_eq_iSup I J ▸ iSup (Bool.rec k h)

theorem of_frequently (h : ∃ᶠ A in large I, Wide (.principal A)) : Wide I := by
  have : Nonempty {A // A ∈ I ∧ Wide (.principal A)} := nonempty_subtype.2 ((eventually_mem I).and_frequently h).exists
  refine alike ⟨.of_frequently (((eventually_mem I).and_frequently h).mono fun A m => .of_le (le_iSup_of_le ⟨A, m⟩ le_rfl)), ?_⟩
    (iSup fun A : {A // A ∈ I ∧ Wide (.principal A)} => A.2.2)
  exact .iSup_le fun A => .of_le (Order.Ideal.principal_le_iff.2 A.2.1)

theorem map (m : IsMap φ) : Wide I → Wide (Space.map φ I) := fun ⟨J, e, f⟩ =>
  ⟨_, (shrinks_map φ).alike e, (tendsto_image _ J).frequently (f.mono fun _ ⟨_, h⟩ => ⟨_, h.push fun n => (m n).choose_spec⟩)⟩

theorem meet {J : Q.Part} (m : IsMap φ) : Wide I → Wide J → Wide (I ⊓ comap φ J) := fun ⟨_, e, f⟩ ⟨J, e', f'⟩ =>
  alike (e.inf ((shrinks_comap φ).alike e')) <| of_frequently <| frequently₂ (f := fun A B => A ⊓ pull φ B)
    (Union.tendsto_inf tendsto_fst ((tendsto_image _ J).comp tendsto_snd)) f f' fun a b => let ⟨_, e, s⟩ := Seen.meet m a b; s.wide.alike e.principal

theorem within (h : Wide I) (k : ∀ A, Low A → .principal A ≲ I → .principal A ≲ J) : I ≲ J := by
  obtain ⟨I', e, f⟩ := h
  refine e.1.trans (.of_frequently (((eventually_mem _).and_frequently f).mono fun A ⟨m, w, h⟩ => le_of_forall_pos_le_add fun η pos => ?_))
  obtain ⟨C, bound⟩ := w.bounded
  obtain ⟨δ, δ0, δ1, small⟩ := ((eventually_le_nhds one_pos).and (Ordinary.small_mul C pos)).exists_gt
  obtain ⟨B, b⟩ := Witness.exists ⟨fun n => (T.S n).τ.loι (π / 2 - δ) _ ≫ w.y n, C, bound.mono fun n => ((T.S n).τ.mass_lo_le ..).trans⟩
  have le := b.within h fun _ => ⟨_, rfl⟩
  specialize k B ⟨_, b, (eventually_le_nhds δ0).mono fun _ _ n => ((T.S n).τ.below_lo ..).mono⟩
    ((within_principal.2 le).trans (e.2.mono (Order.Ideal.principal_le_iff.2 m) le_rfl))
  grw [Within.rfl.ex_le k, ex_principal, le.ex_eq, zero_add, ← small.le]
  refine le_of_tendsto (h.size.sub b.size) (bound.mono fun n l => ?_)
  rw [← sub_div, div_le_iff₀ (T.pos n).2]; grw [le_rank_lo ⟨δ0.le, δ1⟩ (w.y n), l]; linarith

end Wide

end HeartRankSequence.Space
end FormsAsCovers.Summit.Products.Spans
