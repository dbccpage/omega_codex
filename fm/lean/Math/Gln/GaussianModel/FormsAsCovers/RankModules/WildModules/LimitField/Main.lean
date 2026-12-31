import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.Limit
import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.FieldGeneration

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology Degen
open GaussianFoundations.Galois (SitedFieldEmbedding turn)

variable {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] {j : SitedFieldEmbedding k N} {R S : Set Site} {b : N.Sub Unit → N.Sub Unit → ℝ}

omit [Complete k] [Products k] in
theorem Acts.keeps (h : Acts j) {a : Op k} {X : N.Sub Unit} (o : On S X) (l : Lies Sᶜ a) : Keeps (a.map j.toHom) X :=
  (turn_unit ..).ge.trans (turn_le_of_lies h o l)

theorem Degen.exists_injection (c : R.Countable) :
    ∃ (f : Site ↪ Site) (B : Set Site), B.Countable ∧ Disjoint R B ∧ (∀ s ∉ B, f s = s) ∧ (Set.range f)ᶜ.Infinite := by
  obtain ⟨u, inj, new⟩ := Site.exists_new ℕ c
  obtain ⟨f, a, b⟩ : ∃ f : Site → Site, (∀ n, f (u n) = u (2 * n)) ∧ ∀ s ∉ Set.range u, f s = s :=
    ⟨Function.extend u (fun n => u (2 * n)) id, inj.extend_apply _ _, Function.extend_apply' _ _⟩
  have key {s n} (e : f s = u n) : ∃ m, s = u m ∧ n = 2 * m := by
    obtain ⟨m, rfl⟩ : s ∈ Set.range u := by_contra fun h => h ⟨n, e ▸ b s h⟩
    exact ⟨m, rfl, inj (e ▸ a m)⟩
  have half {s t} (m : t ∈ Set.range u) (e : f s = f t) : s = t := by
    obtain ⟨n, rfl⟩ := m
    obtain ⟨m, rfl, e⟩ := key (e.trans (a n))
    exact congrArg u (by omega)
  exact ⟨⟨f, fun s t e => by grind⟩, _, Set.countable_range u, Set.disjoint_right.2 (Set.forall_mem_range.2 new), b,
    Set.infinite_of_injective_forall_mem (f := fun n => u (2 * n + 1)) (fun _ _ e => by simpa using inj e) fun n ⟨s, e⟩ =>
      (key e).elim fun _ h => by omega⟩

theorem IsGain.nonempty_degeneration (h : IsGain R b) (c : R.Countable) (acts : Acts j) (swaps : j.range.Swaps ⊤) : Nonempty (Degeneration j R b) := by
  obtain ⟨f, B, cB, d, fix, inf⟩ := exists_injection c
  have stay s (m : s ∈ R) := fix s (Set.disjoint_left.1 d m)
  have sub : (Set.range f)ᶜ ⊆ B := Set.compl_subset_comm.1 fun s m => ⟨s, fix s m⟩
  have cf := cB.mono sub
  have off {ι : Type} [Finite ι] {X : N.Sub ι} (Q : Piece N f) (o : On Bᶜ X) : Q.φ X = Q.lax X := by
    rw [Q.φ_apply, isShift.eq (g := 1) o fun s m => (fix s m).symm, perm_one]
  obtain ⟨b', gain, symm, same, copy⟩ := exists_symmetric h
  obtain ⟨I, 𝒰, Q, x, _, le, even⟩ := exists_even c (fun s m => ⟨s, stay s m⟩) inf (F := fun p : Option (Probe N) => p.elim b' Probe.far)
    (Option.rec gain Probe.isGain) (by rintro (_ | p); exacts [@symm, @Probe.symmetric _ _ R p]) none
  obtain ⟨K, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 (Families.supported fun i => (Q i).lin)
  have := Λ.complete Families.closed_supported
  choose ground _ val using fun i => (scalars acts).good ((Q i).good cf)
  have comm {ι : Type} [Finite ι] (a : Op k) (X : N.Sub ι) : turn (limφ Λ cf (j a.graph)) (limφ Λ cf X) ≤ limφ Λ cf (turn (j a.graph) X) := by
    simpa using turn_limφ (X := X) Λ cf (a := a.map j.toHom) (by simpa using acts _) fun i => ⟨a.map (ground i).toHom, by simp [val]⟩
  obtain ⟨L, _, _, _, emb, e, ψ, u, v⟩ := exists_field acts swaps (good_limφ Λ cf) comm (even_expression Λ cf c stay fun p => @even (some p))
  obtain ⟨e', w⟩ := Λ.exists_emb (ultra 𝒰 fun i => (Q i).lin) (fun _ => .id _) fun _ => trivial
  have lim {ι : Type} [Finite ι] (X : N.Sub ι) : e' (e (ψ X)) = (ultra 𝒰 fun i => (Q i).lin).lim fun i => (Q i).φ X := u X ▸ w (supported_φ cf X)
  refine ⟨{
    sites := B, countable := cB, disjoint := d, I, 𝒰, Q i := (Q i).1, on_bot i := On.mono (Q i).on_bot sub, on_top i := On.mono (Q i).on_top sub
    ground i := (ground i).toEmb, ground_eq i o := (val i _).trans (off _ (j.on o)), K := _, Λ := ultra 𝒰 _, L, emb, e := e'.comp e.toEmb
    e_emb X := by simp [← v, lim, val], φ := ψ, e_φ o := by simp [lim, off _ o], φ_on o := e.on_iff.1 (by rw [u]; exact (good_limφ Λ cf).on o)
    φ_emb := v, img_φ a X := e.le_iff.1 (by simpa [← turn_unit, ← v, u] using comm a X), lift {S Z} s d o := ?_, large {V c} o n l := ?_ }⟩
  · obtain ⟨V, p, o, q⟩ := exists_terms Λ s (e.on o)
    exact ⟨V, fun i => On.mono ((Q i).on_raise cf (o i)) (Set.compl_subset_compl.2 fun s m => ⟨s, m, fix s (Set.disjoint_left.1 d m)⟩),
      by rw [Emb.comp_apply, ← q, w p]; rfl⟩
  · have t := (ultra 𝒰 _).tendsto_rk V
    filter_upwards [(t.mul_const c).eventually_lt (even none o t).1
      (mul_lt_mul_of_pos_left (l.trans_le (same ▸ le)) ((rk_nonneg _).lt_of_ne' (rk_eq_zero.not.2 n)))] with i l
    exact copy (lt_of_eq_of_lt (by ring) ((lt_div_iff₀ (Q i).size_pos).1 l))

end FormsAsCovers.Labels
