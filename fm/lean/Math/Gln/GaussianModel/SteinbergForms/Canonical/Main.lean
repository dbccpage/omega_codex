import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Chain

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E]
  [Tensor E'] [Complete E'] [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn}
  {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N} {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ}

theorem Aimed.proportional (P Q : Aimed X 𝒱) (ne : P.prime ≠ Q.prime) (wild : ∃ φ, P.HasForm φ ∧ Q.HasForm φ ∧ ∃ g : NormOneGroup D FullAdeleRing, φ g ≠ φ 1) :
    ∃ t > 0, ∀ size, ∀ᶠ w in atTop, ∀ {φ level Y Z}, P.IsLevel Y φ level → Q.IsLevel Z φ level →
    ∀ {𝒰 : Ultrafilter ℕ} {B ψ rel} (g), (𝒰 : Filter ℕ) ≤ atTop → Sections.Late 𝓜.v.toGround size 𝒰 B ψ rel → letI y i := 𝓕.translate g (term 𝓜 B ψ (rel i))
      P.Avoids B rel → Q.Avoids B rel → ∀ {E F}, P.Presented Y w E 𝒰 y → Q.Presented Z w F 𝒰 y →
        Tendsto (fun j : ℕ × ℕ => P.sign * P.far Y w E (y j.1) j.2 - t * (Q.sign * Q.far Z w F (y j.1) j.2)) (Filter.curry 𝒰 𝒱) (𝓝 0) := by
  obtain ⟨⟨r⟩, ⟨r'⟩⟩ := And.intro P.nonempty_rest Q.nonempty_rest
  obtain ⟨⟨s, aims, tori, near⟩, s', aims', tori', near'⟩ := And.intro r.exists_plain r'.exists_plain
  obtain ⟨U, t, i, i'⟩ : ∃ U t, (r.symmetryApproach s).Imitates (X.hasSpecialPoints U) t ∧ (r'.symmetryApproach s').Imitates (X.hasSpecialPoints U) t := by
    classical
    have : Fact P.prime.Prime := letI := P.datum; inferInstance
    have : Fact Q.prime.Prime := letI := Q.datum; inferInstance
    let 𝔭 := letI := P.datum; P.A.G.c.𝔭
    let 𝔮 := letI := Q.datum; Q.A.G.c.𝔭
    obtain ⟨⟨u, a⟩, v, b⟩ := And.intro (tori {𝔭.place, 𝔮.place} (Finset.mem_insert_self ..)) (tori' {𝔭.place, 𝔮.place} (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have apart : 𝔭.full.Apart 𝔮.full := (𝔭.isAt_split _).apart (𝔮.isAt_split _) fun e => ne ((CM.pnorm_place 𝔭).symm.trans (e ▸ CM.pnorm_place 𝔮))
    exact ⟨_, 𝔭.full.sl u * 𝔮.full.sl v, a _ (show 𝔭.full.slAt _ = _ by simp [apart.slAt_sl]), b _ (show 𝔮.full.slAt _ = _ by simp [apart.symm.slAt_sl])⟩
  have descend {φ} (h : P.HasForm φ) : ∃ k : C(Position, ℂ), ∀ g, k (.of g) = φ g.1 :=
    let ⟨_, _, _, f, _, e⟩ := h; (Position.exists_form f _).imp fun _ k g => (k g).trans (e _)
  obtain ⟨_, form, form', g, varies⟩ := wild
  obtain ⟨f, e⟩ := descend form
  replace varies : f (.of g) ≠ f (.of 1) := by rwa [e, e]
  have pos := letI := P.datum; P.A.sign_pos P.s
  have pos' := letI := Q.datum; Q.A.sign_pos Q.s
  refine ⟨_, div_pos pos pos', fun size => (eventually_ge_atTop fun _ => n ^ 3 * (6 * n * (|size| + 1))).mono
    fun w wide φ l Y Z level level' 𝒰 B ψ rel g free late off off' F F' pres pres' => ?_⟩
  have := Unbounded.of_le_atTop free
  obtain ⟨u, act, one, -⟩ := 𝓕.exists_translate g
  obtain ⟨k, eq⟩ := descend (level.imp fun _ => .imp fun _ => .imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  obtain ⟨y, gives, a⟩ := near u (r.sees form e s) varies (r.cuts level eq) (r.gives ⟨late, w, wide⟩ act one off pres)
  obtain ⟨z, gives', b⟩ := near' u (r'.sees form' e s') varies (r'.cuts level' eq) (r'.gives ⟨late, w, wide⟩ act one off' pres')
  have := ((a.add (i.tendsto i' aims aims' (r.sees form e s) (r'.sees form' e s') varies (r.cuts level eq s) (r'.cuts level' eq s') u gives gives')).sub b).const_mul
    (letI := P.datum; P.sign * P.A.factor P.s)
  rw [add_zero, sub_zero, mul_zero] at this
  refine this.congr fun j => ?_
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (mul_ne_zero_iff.1 pos.ne') (mul_ne_zero_iff.1 pos'.ne')
  simp only [Pi.sub_apply, Aimed.sign]; field_simp; ring

end SteinbergForms.Canonical
