from .autopoiesis_error import AutopoiesisError


class LearningCommandError(AutopoiesisError, RuntimeError):
    """A child command completed unsuccessfully."""
