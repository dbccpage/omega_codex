import Gln.GaussianModel.SteinbergForms.Model.ConstantExtension
import Gln.GaussianModel.SteinbergForms.Model.Scopes

namespace SteinbergForms.Scope
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' E'' Fn : Lin} [Tensor E] [Complete E] [IsRich E]
  [Tensor E'] [Complete E'] [Tensor E''] [Complete E''] [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {I : Type} {𝒰 : Ultrafilter I} {g : I → (Full D)ˣ} {sp : CM.Special}

theorem zeroEntropy (𝓜 : Model 𝔰) (A) : ZeroEntropy 𝔰.const.range A := by
  rw [← functions_const, ← 𝓜.const_eq]; exact fun _ => (𝓜.v.noEntropy (A := A) (𝓜.field_eq.ge trivial)).direct

instance (p) (l : I → CM.Label) : HasLim fun i => C.cmValue sp p (l i) :=
  let ⟨_, c, o⟩ := exists_on_of_continuous (C.continuous_cmValue sp p); .of_on c fun i => o (l i)

variable (t : Tendsto g 𝒰 (C.genericAt sp))
include t

theorem exists_point_full {J : Set (CM.NeutralPattern O)} (h : ∀ p ∈ J, p.AtLevel) : ∃ x : SitedFieldEmbedding (full C h).Far (FieldUltrapower 𝒰 (LegField C.N)),
    (∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), x ((full C h).const X) = udiag 𝒰 _ X) ∧ ∀ q, x ((full C h).coord q) = ulim 𝒰 fun i => C.cmValue sp q.1 (g i * q.2.1, q.2.2) := by
  have : SameType ((full C h).const.transfer (udiag 𝒰 _)) (full C h).coord fun q => ulim 𝒰 fun i => C.cmValue sp q.1 (g i * q.2.1, q.2.2) := by
    rintro α _ p q _ ⟨X, -, rfl⟩
    have l := (C.tendsToType_cmValue sp p (fun a => ((q a).1.1, (q a).2.1.1, (q a).2.2)) _ (SitedFieldEmbedding.range_self _ X)).comp t
    have r := tendsto_rk_ultralimit 𝒰 fun i => Lin.Sub.sigma (fun a => perm (p a) (C.cmValue sp (q a).1 (g i * (q a).2.1, (q a).2.2))) ⊓ X
    rw [← (full C h).emb.rk_eq]
    simpa [blockOf, -Emb.rk_eq] using tendsto_nhds_unique r (l.congr fun i => by simp [blockOf, -Emb.rk_eq])
  obtain ⟨σ, a, b⟩ := this.exists_emb
  exact ⟨σ.after (.id _) fun _ _ _ => (full C h).generates.ge trivial, fun X => (a _ ((full C h).const.range_self X)).trans (by simp), b⟩

theorem exists_limit [Unbounded (𝒰 : Filter I)] (𝓜 : Model 𝔰) {i : SitedFieldEmbedding E E'} {a : SitedFieldEmbedding E' Fn} {β} (free : IsFree i 𝔰.const a β) (gen : a.range ⊔ β.range = ⊤) {u : SitedFieldEmbedding E' E''} {b}
    (e : u.comp i = SitedFieldEmbedding.comp b 𝔰.incl) : ∃ x : SitedFieldEmbedding Fn (FieldUltrapower 𝒰 E''), (∀ {ι : Type} [Finite ι] (X : E'.Sub ι), x (a X) = udiag 𝒰 _ (u X)) ∧
      ∀ q, x (β (𝔰.coord q)) = ulim 𝒰 fun i => b (C.cmValue sp q.1 (g i * q.2.1, q.2.2)) := by
  have le : 𝔰.IsConstantExtension₃ (full C fun _ => 𝔰.level) := ⟨fun _ _ X _ => SitedFieldEmbedding.range_self (.id _) X, rfl⟩
  replace e {ι : Type} [Finite ι] (X : E.Sub ι) : u (i X) = b (𝔰.incl X) := congr($e X)
  have incl {ι : Type} [Finite ι] (X : E.Sub ι) : le.incl X = 𝔰.incl X := le.incl_incl X
  obtain ⟨⟨𝓜', -⟩, 𝒱, l⟩ := And.intro (le.exists_model 𝓜) (exists_ultrafilter_le (C.genericAt .std ×ˢ (atTop : Filter ℕ)))
  have : Unbounded 𝒱.1 := ⟨_, tendsto_snd.mono_left l⟩
  obtain ⟨x, x₁, x₂⟩ := exists_point_full t fun _ => 𝔰.level
  obtain ⟨y, y₁, y₂⟩ := exists_point_full (tendsto_fst.mono_left l) fun _ => 𝔰.level
  obtain ⟨z, z₁, z₂⟩ := 𝔰.exists_point (tendsto_fst.mono_left l)
  have : IsFree i 𝔰.const ((udiag 𝒰 _).comp u) (((b.upow 𝒰).comp x).comp le.far) := by
    refine ⟨by simp [x₁, e, incl], fun A s _ p => ((IsFree.upow i z z₁).imitate A s p).imp fun X h Y m => (h Y m).trans_eq' (congrArg _ ?_)⟩
    refine .trans ?_ (((IsFree.upow b x x₁).generic (IsFree.upow b y y₁).agree (zeroEntropy 𝓜') (le.far A) (u Y)).antisymm
      ((IsFree.upow b y y₁).generic (IsFree.upow b x x₁).agree (zeroEntropy 𝓜') _ _))
    rw [← (u.upow 𝒱).excess_hom_eq]
    exact congrArg₂ _ (by simp) (𝔰.ext ((u.upow 𝒱).comp ((i.upow 𝒱).comp z)) (((b.upow 𝒱).comp y).comp le.far) (by simp [y₁, z₁, e, incl]) (by simp [y₂, z₂, e]) A)
  obtain ⟨σ, p, q⟩ := free.exists_emb (zeroEntropy 𝓜) this
  exact ⟨σ.after (.id _) fun _ _ _ => gen.ge trivial, p, fun _ => (q _).trans (by simp [x₂])⟩

end SteinbergForms.Scope
