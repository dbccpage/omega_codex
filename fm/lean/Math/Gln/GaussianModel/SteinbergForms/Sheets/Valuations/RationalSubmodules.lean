import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Independence
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section

namespace SteinbergForms.Sheets.Valuations
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology
variable {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

theorem gens_ball_le {Y : K.Mod ι} (l : Y ≤ ball 0) (s : ℝ) : gens Y (ball s) ≤ rk (lead s Y) := by
  refine le_of_tendsto (tendsto_gens ..) (eventually_nhdsWithin_of_forall fun t (p : 0 < t) => ?_)
  refine le_trans (le_of_eq ?_) (slope_len_ball Y (s := -t + s) (t := s) (by linarith)).2
  rw [len_eq_of_le_left (twist_le Y p.le) (ball s), len_twist_left .., sup_comm]; simp

theorem gens_smul {J : K.Mod Unit} {Y Z : K.Mod ι} (y : Apart J Y) (z : Apart J Z) : gens (J • Y) (J • Z) = frk J * gens Y Z :=
  tendsto_nhds_unique (tendsto_gens ..) <| ((tendsto_gens Y Z).const_mul _).congr fun t => by
    rw [← smul_twist, ← smul_sup_eq .., len_smul_right .., mul_div_assoc]

theorem rk_lead_map {Φ : K.Sub ι} {f : Mat ι κ} (h : rk Φ ≤ rk ((red Φ).map f)) {G : K.Mod ι} (l : G ≤ sub Φ) (t : ℝ) :
    rk (lead t (G.map f)) = rk (lead t G) ∧ (lat Φ).map f = lat (Φ.map f) := by
  have r : rk ((red Φ).map f) ≤ rk (Φ.map f) := by simpa using rk_mono (red.map_le Φ f)
  have e := lat_map (eq_of_le_of_rk_le (red.map_le Φ f) (by simpa using (rk_map_le f Φ).trans h)).symm
  have inj : sub Φ ⊓ Lin.Sub.ker f = ⊥ := by
    simpa using congr(sub $(rk_eq_zero.1 (le_antisymm (a := rk (Φ ⊓ Lin.Sub.ker f)) (by linarith [rk_exact f Φ]) (rk_nonneg _))))
  have inj' : red Φ ⊓ Lin.Sub.ker f = ⊥ := rk_eq_zero.1 (le_antisymm (by linarith [rk_exact f (red Φ), red.rk_eq Φ]) (rk_nonneg _))
  refine ⟨?_, e.symm⟩
  replace l := (twist_le_sub (t := -t)).2 l
  rw [lead, lead, Hom.map_map]
  generalize twist (-t) G = G at l
  have : G.map f ⊓ ball 0 = (G ⊓ ball 0).map f := by
    refine le_antisymm (fun y m => ?_) (le_inf (map_mono f inf_le_left) (map_le_ball f inf_le_right))
    obtain ⟨u, a, rfl⟩ := Lin.Sub.mem_map.1 m.1
    obtain ⟨v, b, c⟩ := Lin.Sub.mem_map.1 (e.le (Lin.Sub.mem_inf.2 ⟨by rw [Hom.map_map]; exact map_mono f l m.1, m.2⟩))
    have : v - u = 0 := Lin.Sub.mem_bot.1 (inj.le (Lin.Sub.mem_inf.2 ⟨sub_mem (Lin.Sub.mem_inf.1 b).1 (l a), by simp [c]⟩))
    exact Lin.Sub.mem_map.2 ⟨u, ⟨a, sub_eq_zero.1 this ▸ b.2⟩, rfl⟩
  rw [← fib_inf_ball, this, fib_map f inf_le_right, fib_inf_ball]
  exact rk_map_eq fun x m z => inj'.le ⟨fib_le_red l m, z⟩

variable (F) in
structure Val where
  Ω : Lin
  [tensor : Tensor Ω]
  [valued : ValuedField Ω]
  emb : SitedFieldEmbedding F Ω
attribute [instance] Val.tensor Val.valued

variable (F) in
structure Kernels where
  Mem {ι : Type} [Finite ι] : F.Sub ι → Prop
  bot {ι : Type} [Finite ι] : Mem (⊥ : F.Sub ι)
  inf {ι : Type} [Finite ι] {X Y : F.Sub ι} : Mem X → Mem Y → Mem (X ⊓ Y)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {X : F.Sub ι} : Mem X → Mem (X.comap f)
  perm {ι : Type} [Finite ι] (g) {X : F.Sub ι} : Mem X → Mem (perm g X)

def Rational (P : Kernels F) (M : ∀ v : Val F, v.Ω.Mod ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X : F.Sub κ) (f : Mat κ ι), P.Mem X ∧ ∀ v, M v = (lat (v.emb X)).map f

variable {P : Kernels F} {M M' : ∀ v : Val F, v.Ω.Mod ι} {N : ∀ v : Val F, v.Ω.Mod κ} {I J : ∀ v : Val F, v.Ω.Mod Unit} {v w : Val F}

namespace Rational
protected theorem lat {X : F.Sub ι} (h : P.Mem X) : Rational P fun v => lat (v.emb X) := ⟨_, _, X, 1, h, by simp⟩

theorem congr : Rational P M → (∀ v, M' v = M v) → Rational P M' | ⟨_, _, X, f, h, e⟩, k => ⟨_, _, X, f, h, fun v => (k v).trans (e v)⟩

protected theorem ball : Rational P (ι := ι) fun _ => ball 0 :=
  (Rational.lat (P.comap (0 : Mat ι ι) P.bot)).congr fun v => by rw [← lat_top]; congr 1; ext; simp

theorem le_ball : Rational P M → ∀ v, M v ≤ ball 0 | ⟨_, _, _, f, _, e⟩, v => e v ▸ map_le_ball f (lat_le_ball _)

theorem rk_span : Rational P M → ∀ v w, rk (span (M w)) = rk (span (M v))
  | ⟨_, _, X, f, _, e⟩, v, w => by rw [e, e, Hom.map_map, Hom.map_map, span_lat, span_lat, ← Hom.map_map, ← Hom.map_map, Emb.rk_eq, Emb.rk_eq]

protected theorem map (g : Mat ι κ) : Rational P M → Rational P fun v => (M v).map g
  | ⟨_, _, X, f, h, e⟩ => ⟨_, _, X, g.comp f, h, fun v => by simp only [e, Lin.Sub.map_map]⟩

protected theorem move (g) : Rational P M → Rational P fun v => move g (M v)
  | ⟨_, _, X, f, h, e⟩ => ⟨_, _, _, f, P.perm g h, by simp [e]⟩

theorem inf_comap (h : Mat ι κ) : Rational P M → Rational P N → Rational P fun v => M v ⊓ (N v).comap h
  | ⟨_, _, X, f, x, e⟩, ⟨_, _, Y, g, y, e'⟩ => ⟨_, _, X.prod Y ⊓ Lin.Sub.ker ((h.comp f).comp .fst - g.comp .snd), f.comp .fst,
    P.inf (P.inf (P.comap _ x) (P.comap _ y)) (P.comap _ P.bot), fun v => by
      simp only [e, e', Hom.map_inf, Hom.map_comap, Lax.map_bot, Lax.map_prod]
      rw [← lat_inf_ker, lat_prod, ← Lin.Sub.map_map, ← map_inf_comap]; congr 1
      ext u; rw [mem_map_fst]; simp [Lin.Sub.Rel, sub_eq_zero, and_assoc, eq_comm (a := h.app _)]⟩

protected theorem inf (m : Rational P M) (n : Rational P M') : Rational P fun v => M v ⊓ M' v := (m.inf_comap 1 n).congr (by simp)

protected theorem sup (m : Rational P M) (n : Rational P M') : Rational P fun v => M v ⊔ M' v :=
  (((Rational.ball.inf_comap .fst m).inf_comap .snd n).map (.fst + .snd)).congr fun v => by
    rw [Lin.Sub.sup_eq_map, inf_assoc, ← ball_prod]; congr 1
    exact (inf_of_le_right (inf_le_inf (Lin.Sub.comap_mono _ (m.le_ball v)) (Lin.Sub.comap_mono _ (n.le_ball v)))).symm

protected theorem pow (h : Rational P I) (ι : Type) [Finite ι] : Rational P fun v => (I v).pow ι := by
  have (s : Finset ι) : Rational P fun v => ball 0 ⊓ s.inf fun i => (I v).comap (.pull fun _ => i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using Rational.ball
    | cons i s _ k => exact (k.inf_comap (.pull fun _ => i) h).congr fun v => by rw [Finset.inf_cons]; ac_rfl
  exact (this _).congr fun v => (inf_of_le_right fun x m => mem_ball_iff.2 fun i => h.le_ball v (Lin.Sub.mem_pow.1 m i)).symm

theorem exists_apart : Rational P M → ∀ Y : F.Sub κ, ∃ g, ∀ v : Val F, Apart (sub (v.emb Y)) (move g (M v))
  | ⟨_, _, X, f, _, e⟩, Y => by
    obtain ⟨S, c, o⟩ := exists_on Y
    refine (exists_on_compl c X).imp fun g k v => ?_
    have a := v.emb.on o; have b := v.emb.on k
    rw [e, Hom.map_map, move_lat, ← v.emb.map_perm]; sites

theorem exists_mul : Rational P I → Rational P J → ∃ g, (∀ v, Apart (I v) (move g (J v))) ∧ Rational P fun v => I v * move g (J v)
  | ⟨α, _, X, f, x, e⟩, ⟨β, _, Y, h, y, e'⟩ => by
    obtain ⟨S, c, o⟩ := exists_on X
    obtain ⟨g, k⟩ := exists_on_compl c Y
    have r : Rational P J := ⟨_, _, Y, h, y, e'⟩
    have a (v : Val F) : Apart (move g (J v)) (sub (v.emb X)) := by
      have a := v.emb.on o; have b := v.emb.on k
      rw [e', Hom.map_map, move_lat, ← v.emb.map_perm]; sites
    refine ⟨g, fun v => by have := a v; rw [e]; sites, (((Rational.lat x).inf ((r.move g).pow α)).map f).congr fun v => ?_⟩
    have := a v
    rw [mul_comm, mul_eq_smul, e, smul_map f, smul_lat .., lat, inf_assoc, inf_of_le_right (((r.move g).pow α).le_ball v)]
end Rational

variable (P v w) in
def Same : Prop := ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) ⦃X⦄, P.Mem X → rk ((red (w.emb X)).map f) = rk ((red (v.emb X)).map f)

variable (P v) in
def Packed : Prop := ∀ (ι : Type) [Finite ι] [Nonempty ι], ∃ Φ : F.Sub (ι ⊕ Unit), IsPacking Φ ∧ P.Mem Φ ∧
  ∀ ⦃κ : Type⦄ [Finite κ] (f : Mat _ κ), rk (Φ.map f) ≤ rk ((red (v.emb Φ)).map f)

namespace Same
variable (h : Same P v w)
include h

theorem symm : Same P w v := fun _ _ _ _ f _ m => (h f m).symm

theorem packed (p : Packed P v) : Packed P w := fun ι _ _ => let ⟨Φ, a, b, c⟩ := p ι; ⟨Φ, a, b, fun _ _ f => (c f).trans (h f b).ge⟩

theorem rk_fib : Rational P M → rk (fib (M w)) = rk (fib (M v)) | ⟨_, _, _, f, x, e⟩ => by simpa [e] using h f x

theorem gens_eq : Rational P M → Rational P M' → gens (M w) (M' w) = gens (M v) (M' v)
  | ⟨_, _, X, f, x, e⟩, r => by
    have := h.rk_fib ((Rational.lat x).inf_comap f r)
    simp only [lat, inf_comm _ (Lin.Sub.comap f _), ← inf_assoc, fib_inf_ball] at this
    simp [e, gens_map, gens_lat, this]

theorem exists_unit [Nonempty ι] (p : Packed P v) (m : Rational P M) : ∃ I : ∀ v : Val F, v.Ω.Mod Unit, Rational P I ∧
    ∀ u, u = v ∨ u = w → ∀ t, rk (lead t (I u)) = rk (lead t (M u)) / Nat.card ι := by
  obtain ⟨Φ, p, k, r⟩ := p ι
  obtain ⟨g, a⟩ := m.exists_apart (packBase Φ)
  refine ⟨_, ((Rational.lat k).inf_comap .fst (m.move g)).map .snd, fun u e t => ?_⟩
  have key {κ : Type} [Finite κ] (f : Mat _ κ) (i : Φ ⊓ Lin.Sub.ker f = ⊥) := rk_lead_map (Φ := u.emb Φ) (f := f) (by
    rw [Emb.rk_eq, ← rk_exact f Φ, i, rk_bot, zero_add]; obtain rfl | rfl := e; exacts [r f, h f k ▸ r f])
    (G := lat (u.emb Φ) ⊓ (move g (M u)).comap .fst) (inf_le_of_left_le inf_le_left) t
  have a := a u
  have q := p.hom u.emb.toHom
  rw [Hom.map_packBase] at a
  rw [(key _ p.injective).1, ← (key _ p.functional).1, map_inf_comap, (key _ p.functional).2, q.packs.map_fst, lat, inf_assoc,
    inf_of_le_right ((m.move g).le_ball u), inf_comm, Lax.map_pow, ← lat_smul a, lead_lat_smul t a, rk_inf_pow (by sites)]
  simp [q.rk_base, div_eq_mul_inv]
end Same

end SteinbergForms.Sheets.Valuations
